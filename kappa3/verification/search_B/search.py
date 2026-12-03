#!/usr/bin/env python3
"""Independent encoder; only oracle.c is reused from search A.
See REPORT.md for mathematical scope. Journals contain every lazy clause.
"""
import argparse, ctypes as ct, itertools as it, json, time, os
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
P=it.combinations
def pop(m): return bin(m).count("1")
lib=ct.CDLL(os.path.join(os.path.dirname(__file__),'liboracle.so'))
def bits(m):
    return [i for i in range(m.bit_length()) if m>>i&1]
def comps(a,m):
    out=(ct.c_uint32*32)(); k=lib.components((ct.c_uint32*32)(*a),m,out)
    return list(out[:k])
class Encoding:
    def __init__(self,n,k,tree=5,lemmas=True,closure=True,strong=True):
        self.n=n; self.k=k; self.pool=IDPool(); self.cl=[]
        self.e={p:self.pool.id(('edge',)+p) for p in P(range(n),2)}
        E=self.E; add=self.cl.append; card=self.card
        for x,y in P(range(k),2): add([-E(x,y)])
        for v in range(n): card([E(v,u) for u in range(n) if u!=v],3,False)
        for v in range(k,n):
            card([E(v,u) for u in range(k)],1,False)
            card([E(v,u) for u in range(k)],tree-1)
        # Order outside rows by their binary I-neighbourhood. Prefix equality
        # is forced inductively; existential extensions exist for sorted rows.
        for v in range(k,n-1):
            guard=[]
            for u in range(k):
                x,y=E(u,v),E(u,v+1); add(guard+[-x,y])
                q=self.pool.id(); add(guard+[x,y,q]); add(guard+[-x,-y,q]); guard=[-q]
        # Revision 2: lex leaders for transpositions preserving I and its complement.
        # A globally lexicographically least labelled edge vector satisfies these
        # AND the outside-row ordering above. No graph is lost up to relabelling.
        for group in ((range(k),range(k,n)) if strong else ()):
            for u,v in P(group,2):
                perm=list(range(n));perm[u],perm[v]=v,u
                guard=[]
                for (x,y),left in self.e.items():
                    right=E(perm[x],perm[y])
                    if left==right:continue
                    add(guard+[-left,right])
                    q=self.pool.id();add(guard+[left,right,q]);add(guard+[-left,-right,q]);guard=[-q]
        if closure:
            f={p:self.pool.id() for p in self.e}
            F=lambda x,y:f[tuple(sorted((x,y)))]
            for p in self.e: add([-self.e[p],f[p]])
            add([-x for x in f.values()])
            for x,y in P(range(n),2):
                card([F(v,u) for v in (x,y) for u in range(n) if u not in (x,y)],n-1,guard=[F(x,y)])
        self.W=[]; self.L=[]
        if not lemmas: return
        for v in range(n):
            w=self.pool.id(); l=self.pool.id(); self.W.append(w); self.L.append(l)
            row=[E(v,u) for u in range(n) if u!=v]
            card(row,3,guard=[-w]); card(row,4,False,guard=[w])
            card(row,min(4,k-1),guard=[-l])
        W,L=self.W,self.L; add(W[:])
        # Revision 5: static consequences of starcount on degree-3/4 leaves.
        # For 15<=n<=18, r=18-n leaves of degree 3 and 4-r leaves
        # of degree <=4 would give sum degrees <=16-r=n-2, impossible.
        if 15<=n<=18:
            high=[]
            for v in range(n):
                q=self.pool.id();high.append(q)
                card([E(v,u) for u in range(n) if u!=v],5,False,guard=[-q])
            r=18-n
            for u in range(n):
                for leaves in P([v for v in range(n) if v!=u],4):
                    base=[-E(u,v) for v in leaves]+[E(x,y) for x,y in P(leaves,2)]
                    for small in P(leaves,r):
                        add(base+[-W[v] for v in small]+[high[v] for v in leaves if v not in small])
        for v in range(n):
            ew=[]
            for u in range(n):
                if v==u: continue
                q=self.pool.id(); ew.append(q)
                add([-q,E(v,u)]); add([-q,W[u]]); add([-E(v,u),-W[u],q])
            if n>=14: card(ew,3) # wneigh + starcount: four W neighbours force n<=13
            add(ew+[L[v]]) # no W neighbour => H-v Hamiltonian
        for x,y,z in P(range(n),3):
            for u,v,t in ((x,y,z),(x,z,y),(y,z,x)):
                add([-W[u],-W[v],-E(u,v),-E(u,t),-E(v,t)])
        for w in range(n):
            for tri in P([x for x in range(n) if x!=w],3):
                x,y,z=tri; base=[-W[w]]+[-E(w,t) for t in tri]
                edges=[E(x,y),E(x,z),E(y,z)]
                add(base+[-t for t in edges]+[L[w]]) # simplicial deletion
                witnesses=[]
                for t in tri:
                    q=self.pool.id(); witnesses.append(q)
                    add([-q,L[t]])
                    for u in tri:
                        if u!=t: add([-q,-E(t,u)])
                # Nonclique => isolated neighbour t with H-t Hamiltonian.
                for edge in edges: add(base+[edge]+witnesses)
        # Common-neighbour inequality: if L[v] and uv, at least two
        # neighbours t of u (other than v) are not adjacent to v.
        for v in range(n):
            for u in range(n):
                if u==v: continue
                witnesses=[]
                for t in range(n):
                    if t in (u,v): continue
                    q=self.pool.id(); witnesses.append(q)
                    add([-q,E(u,t)]); add([-q,-E(v,t)])
                card(witnesses,2,False,guard=[-L[v],-E(u,v)])
    def E(self,x,y): return self.e[tuple(sorted((x,y)))]
    def card(self,lits,bound,upper=True,guard=None):
        if upper and bound>=len(lits): return
        enc=(CardEnc.atmost if upper else CardEnc.atleast)(lits=lits,bound=bound,vpool=self.pool,encoding=EncType.seqcounter)
        self.cl.extend(c+(guard or []) for c in enc.clauses)

def violations(enc,a,tree=5,ham=True,lemmas=True):
    n,k=enc.n,enc.k; E=enc.E; full=(1<<n)-1
    adj=(ct.c_uint32*32)(*a); buf=(ct.c_uint32*64)(); new=[]
    def pattern(vs): return [-E(x,y) if a[x]>>y&1 else E(x,y) for x,y in P(vs,2)]
    if lemmas:
        for u in range(n):
            for leaves in P(bits(a[u]),4):
                if any(a[x]>>y&1 for x,y in P(leaves,2)):continue
                if n<=1+sum(pop(a[x]) for x in leaves):continue
                cl=[-E(u,x) for x in leaves]+[E(x,y) for x,y in P(leaves,2)]
                cl+=list({E(x,y) for x in leaves for y in range(n) if y!=x and not a[x]>>y&1})
                new.append(('starcount',cl))
        if new:return new
    if tree==5:
        count=lib.trees6(n,adj,buf,40)
        new += [('tree',pattern(bits(buf[j]))) for j in range(count)]
    else:
        for vs in P(range(n),tree+1):
            mask=sum(1<<v for v in vs)
            if sum(pop(a[v]&mask) for v in vs)==2*tree and len(comps(a,mask))==1:
                new.append(('tree',pattern(vs)))
                if len(new)>=40: break
    if new:return new
    for r in range(4 if lemmas else 3):
        for cut in P(range(n),r):
            cs=comps(a,full^sum(1<<v for v in cut))
            if len(cs)<=1:continue
            if r==3 and len(cs)==2 and min(pop(c) for c in cs)==1:continue
            cl=[E(u,v) for c,d in P(cs,2) for u in bits(c) for v in bits(d)]
            new.append(('cut3' if r==3 else 'connectivity',cl))
            if len(new)>=20:return new
    if new:return new
    count=lib.indep_sets(n,adj,k+1,buf,20)
    if count:return [('alpha',[E(x,y) for x,y in P(bits(buf[j]),2)]) for j in range(count)]
    count=lib.tough_viol(n,adj,buf,20)
    for j in range(count):
        cs=comps(a,full^buf[j]); new.append(('tough',[E(u,v) for c,d in P(cs,2) for u in bits(c) for v in bits(d)]))
    if new:return new
    if ham:
        cyc=(ct.c_int*(n*16))(); count=lib.ham_cycles(n,adj,cyc,16)
        for j in range(count):
            seq=list(cyc[j*n:(j+1)*n]); assert sorted(seq)==list(range(n))
            assert all(a[seq[i]]>>seq[(i+1)%n]&1 for i in range(n))
            new.append(('ham',[-E(seq[i],seq[(i+1)%n]) for i in range(n)]))
    return new

def main():
    p=argparse.ArgumentParser(); p.add_argument('n',type=int);p.add_argument('k',type=int)
    p.add_argument('--seconds',type=float,default=120);p.add_argument('--prefix',required=True)
    p.add_argument('--tree',type=int,default=5);p.add_argument('--no-lemmas',action='store_true');p.add_argument('--no-closure',action='store_true');p.add_argument('--no-ham',action='store_true');p.add_argument('--fix');p.add_argument('--proof',action='store_true')
    args=p.parse_args(); t0=time.monotonic(); enc=Encoding(args.n,args.k,args.tree,not args.no_lemmas,not args.no_closure,strong=not bool(args.fix))
    if args.fix:
        a=json.load(open(args.fix)); enc.cl += [[e if a[x]>>y&1 else -e] for (x,y),e in enc.e.items()]
    identity={key:getattr(args,key) for key in ('n','k','tree','no_lemmas','no_closure','no_ham','fix')}
    metafile=args.prefix+'.identity.json'
    if os.path.exists(metafile): assert json.load(open(metafile))==identity, 'Incompatible resume settings'
    else: json.dump(identity,open(metafile,'w'),indent=2)
    journal=args.prefix+'.lazy.jsonl'; old=[]
    if os.path.exists(journal):
        for line in open(journal):old.append(json.loads(line)[1])
    s=Solver(name='cadical195',bootstrap_with=enc.cl+old,with_proof=args.proof)
    print(json.dumps({'event':'start','args':vars(args),'revision':5,'static':len(enc.cl),'vars':enc.pool.top,'resumed':len(old)}),flush=True)
    stats={}; iterations=0; last=t0
    with open(journal,'a',buffering=1) as log:
        while time.monotonic()-t0<args.seconds:
            if not s.solve():
                result='UNSAT';break
            iterations+=1; model=set(x for x in s.get_model() if x>0); a=[0]*args.n
            for (x,y),e in enc.e.items():
                if e in model:a[x]|=1<<y;a[y]|=1<<x
            new=violations(enc,a,args.tree,not args.no_ham,not args.no_lemmas)
            if not new:
                result='FOUND';json.dump(a,open(args.prefix+'.graph.json','w'));break
            for kind,cl in new:
                assert all((lit>0)!=(abs(lit) in model) for lit in cl)
                log.write(json.dumps([kind,cl])+'\n');s.add_clause(cl);old.append(cl);stats[kind]=stats.get(kind,0)+1
            if time.monotonic()-last>10:
                print(json.dumps({'event':'progress','iterations':iterations,'seconds':time.monotonic()-t0,'stats':stats,'solver':s.accum_stats()}),flush=True);last=time.monotonic()
        else:result='TIMEOUT'
    elapsed=time.monotonic()-t0
    if result=='UNSAT':
        with open(args.prefix+'.cnf','w') as f:
            f.write(f'p cnf {enc.pool.top} {len(enc.cl)+len(old)}\n')
            for cl in enc.cl+old:f.write(' '.join(map(str,cl))+' 0\n')
        if args.proof:
            with open(args.prefix+'.drat','w') as f:f.write('\n'.join(s.get_proof())+'\n')
    row={'event':'end','result':result,'n':args.n,'alpha':args.k,'seconds':elapsed,'iterations':iterations,'stats':stats,'solver':s.accum_stats()}
    json.dump(row,open(args.prefix+'.result.json','w'),indent=2);print(json.dumps(row),flush=True)
if __name__=='__main__':main()
