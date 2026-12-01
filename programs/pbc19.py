# Search: prime, 3-connected, tree<=5, alpha>=5, Bondy-Chvatal (n-1)-closure not complete.
# Exact encoding of "closure incomplete": a second graph f >= e that is stable and not complete.
import sys, itertools, time, os
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=int(sys.argv[1]); KAP=int(os.environ.get('KAP',3)); ISZ=int(os.environ.get('ISZ',KAP+2)); TREE=int(os.environ.get("TREEV",KAP+3)); PRIME=(len(sys.argv)<3 or sys.argv[2]!="noprime")
cnt=0
def new():
    global cnt; cnt+=1; return cnt
e={}; f={}
for a in range(n):
    for b in range(a+1,n): e[(a,b)]=new()
for a in range(n):
    for b in range(a+1,n): f[(a,b)]=new()
def E(a,b): return e[(min(a,b),max(a,b))]
def F(a,b): return f[(min(a,b),max(a,b))]
s=Cadical153()
for a,b in itertools.combinations(range(ISZ),2): s.add_clause([-E(a,b)])      # independent 5-set
for p in e: s.add_clause([-e[p],f[p]])
s.add_clause([-f[p] for p in f])                                             # f not complete
top=cnt
for a in range(n):                                                           # min degree >= 3
    c=CardEnc.atleast(lits=[E(a,b) for b in range(n) if b!=a],bound=KAP,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
for a,b in itertools.combinations(range(n),2):                               # f stable
    lits=[F(a,x) for x in range(n) if x not in (a,b)]+[F(b,x) for x in range(n) if x not in (a,b)]
    c=CardEnc.atmost(lits=lits,bound=n-1,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl+[F(a,b)])
if os.environ.get('W3'):
    # World 1 is empty (Theorem W1): a vertex-minimal counterexample at kappa=3 has a degree-3 vertex
    sel=[]
    for a_ in range(n):
        top+=1; tv=top; sel.append(tv)
        c=CardEnc.atmost(lits=[E(a_,b) for b in range(n) if b!=a_],bound=3,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
        for cl in c.clauses: s.add_clause(cl+[-tv])
    s.add_clause(sel)
    if os.environ.get('WN'):
        # exact degree-3 indicators (min degree is 3): not sel[v] -> degree >= 4
        for a_ in range(n):
            c=CardEnc.atleast(lits=[E(a_,b) for b in range(n) if b!=a_],bound=4,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
            for cl in c.clauses: s.add_clause(cl+[sel[a_]])
        # W-Neigh (1): adjacent degree-3 vertices have no common neighbour
        for a_,b in itertools.combinations(range(n),2):
            for c_ in range(n):
                if c_ in (a_,b): continue
                s.add_clause([-sel[a_],-sel[b],-E(a_,b),-E(a_,c_),-E(b,c_)])
        # edge-maximality: no degree-3 vertex whose neighbourhood induces P3
        for w in range(n):
            others=[v for v in range(n) if v!=w]
            for x,y,z in itertools.permutations(others,3):
                if x<z:   # path x - y - z
                    s.add_clause([-sel[w],-E(w,x),-E(w,y),-E(w,z),-E(x,y),-E(y,z),E(x,z)])
    if os.environ.get('ALPHAEQ'):
        # alpha(H)=k exactly in a minimal counterexample: every vertex outside N(W) has degree <= k-1 (H-Hypo)
        kk=int(os.environ['ALPHAEQ']); low=[]
        for a_ in range(n):
            top+=1; lv=top; low.append(lv)
            c=CardEnc.atmost(lits=[E(a_,b) for b in range(n) if b!=a_],bound=kk-1,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
            for cl in c.clauses: s.add_clause(cl+[-lv])
        for a_ in range(n):
            hs=[]
            for b in range(n):
                if b==a_: continue
                top+=1; h=top; hs.append(h)
                s.add_clause([-h,E(a_,b)]); s.add_clause([-h,sel[b]])
            s.add_clause([low[a_]]+hs)
        if os.environ.get('WH'):
            # W-Hypo + H-Hypo: a degree-3 vertex whose neighbourhood is K2+K1 has its isolated neighbour of degree <= k-1;
            # if the neighbourhood is independent, some neighbour has degree <= k-1
            for w in range(n):
                others=[v for v in range(n) if v!=w]
                for x,y,z in itertools.combinations(others,3):
                    base=[-sel[w],-E(w,x),-E(w,y),-E(w,z)]
                    s.add_clause(base+[E(x,y),E(x,z),E(y,z),low[x],low[y],low[z]])
                    for (p,q,r_) in ((x,y,z),(x,z,y),(y,z,x)):
                        s.add_clause(base+[-E(p,q),E(p,r_),E(q,r_),low[r_]])
cnt=top

# static exclusion of every induced tree on TREE vertices (all labelled trees via Pruefer codes)
def prufer_trees(k):
    for code in itertools.product(range(k),repeat=k-2):
        deg=[1]*k
        for c in code: deg[c]+=1
        edges=[]; d=deg[:]
        for c in code:
            for leaf in range(k):
                if d[leaf]==1:
                    edges.append((min(leaf,c),max(leaf,c))); d[leaf]-=1; d[c]-=1; break
        last=[i for i in range(k) if d[i]==1]
        edges.append((last[0],last[1]))
        yield frozenset(edges)
shapes=list(prufer_trees(TREE)) if not os.environ.get('LAZY') else []; pairs6=list(itertools.combinations(range(TREE),2))
for combo in (itertools.combinations(range(n),TREE) if not os.environ.get('LAZY') else []):
    for sh in shapes:
        s.add_clause([(-E(combo[a],combo[b]) if (a,b) in sh else E(combo[a],combo[b])) for a,b in pairs6])
print("static tree clauses added",flush=True)

# symmetry breaking: vertices outside the independent 5-set sorted by their trace on it
for v in range(ISZ,n-1):
    prev=None
    for i in range(ISZ):
        a=E(v,i); b=E(v+1,i)
        pre=[] if prev is None else [-prev]
        s.add_clause(pre+[-a,b])
        if i<ISZ-1:
            q=new()
            s.add_clause(pre+[a,b,q]); s.add_clause(pre+[-a,-b,q]); prev=q
print("symmetry breaking added",flush=True)
full=(1<<n)-1
def conn(adj,mask):
    if mask==0: return True
    st=mask&-mask; seen=st; fr=st
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
    return seen==mask
def comp(adj,mask):
    st=mask&-mask; seen=st; fr=st
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
    return seen
def trees(adj,limit=40):
    out=[]; seen=set()
    for start in range(n):
        for shift in range(n):
            T=1<<start; order=[start]; grown=True
            while grown and len(order)<TREE:
                grown=False
                for i in range(n):
                    v=(i+shift)%n
                    if not T>>v&1 and bin(adj[v]&T).count("1")==1:
                        T|=1<<v; order.append(v); grown=True
                        if len(order)>=TREE: break
            if len(order)>=TREE and T not in seen:
                seen.add(T); out.append(order)
                if len(out)>=limit: return out
    if out: return out
    for combo in itertools.combinations(range(n),TREE):
        M=0
        for v in combo: M|=1<<v
        if sum(bin(adj[v]&M).count("1") for v in combo)==2*(TREE-1) and conn(adj,M): return [list(combo)]
    return out
xor={}
def X(v,a,b):
    a,b=min(a,b),max(a,b)
    if (v,a,b) not in xor:
        d=new(); xor[(v,a,b)]=d; p,q=E(v,a),E(v,b)
        s.add_clause([-d,p,q]); s.add_clause([-d,-p,-q]); s.add_clause([d,-p,q]); s.add_clause([d,p,-q])
    return xor[(v,a,b)]
it=0; t0=time.time()
while True:
    if not s.solve(): print("UNSAT n=%d after %d iterations, %.0fs"%(n,it,time.time()-t0),flush=True); break
    it+=1; model=set(l for l in s.get_model() if l>0)
    adj=[0]*n
    for (a,b),v in e.items():
        if v in model: adj[a]|=1<<b; adj[b]|=1<<a
    added=0
    for order in trees(adj):
        s.add_clause([(-E(a,b) if adj[a]>>b&1 else E(a,b)) for a,b in itertools.combinations(order,2)]); added+=1
    for r in range(0,KAP):
        for S in itertools.combinations(range(n),r):
            m=0
            for v in S: m|=1<<v
            rest=full&~m
            if not conn(adj,rest):
                C=comp(adj,rest); D=rest&~C
                s.add_clause([E(x,y) for x in range(n) if C>>x&1 for y in range(n) if D>>y&1]); added+=1
    if os.environ.get('C4'):
        # Theorem C4 (valid for a vertex-minimal counterexample at kappa=3): a 3-cut cannot
        # separate two parts that both have at least two vertices.
        for S in itertools.combinations(range(n),KAP):
            m=0
            for v in S: m|=1<<v
            rest=full&~m
            if not conn(adj,rest):
                r2=rest
                while r2:
                    C=comp(adj,r2); r2&=~C
                    D=rest&~C
                    if bin(C).count("1")>=2 and bin(D).count("1")>=2:
                        s.add_clause([E(x,y) for x in range(n) if C>>x&1 for y in range(n) if D>>y&1]); added+=1
                        break
    if os.environ.get('ALPHAEQ'):
        cntI=0; kk=int(os.environ['ALPHAEQ'])
        def ext(cur,cand):
            global_found.append(list(cur)) if len(cur)==kk+1 else None
            if len(cur)==kk+1 or len(global_found)>=20: return
            for i,v in enumerate(cand):
                if all(not adj[v]>>x&1 for x in cur):
                    ext(cur+[v],cand[i+1:])
                    if len(global_found)>=20: return
        global_found=[]
        ext([],list(range(n)))
        for combo in global_found:
            s.add_clause([E(x,y) for x,y in itertools.combinations(combo,2)]); added+=1
    if PRIME:
        mods=set()
        for a,b in itertools.combinations(range(n),2):
            M=(1<<a)|(1<<b); grow=True
            while grow:
                grow=False
                for v in range(n):
                    if M>>v&1: continue
                    t=adj[v]&M
                    if t and t!=M: M|=1<<v; grow=True
            if M!=full: mods.add(M)
        for M in list(mods)[:30]:
            mem=[v for v in range(n) if M>>v&1]; out=[v for v in range(n) if not M>>v&1]
            s.add_clause([X(v,mem[0],b) for v in out for b in mem[1:]]); added+=1
    if added==0:
        # 1-toughness on 3-cuts and 4-cuts (larger cuts are automatic by Theorem T-Tough(1))
        for r in (3,4):
            for S in itertools.combinations(range(n),r):
                m=0
                for v in S: m|=1<<v
                rest=full&~m; comps=[]; r2=rest
                while r2:
                    C=comp(adj,r2); r2&=~C; comps.append(C)
                if len(comps)>r:
                    cl=[]
                    for a_,b_ in itertools.combinations(range(len(comps)),2):
                        cl+=[E(x,y) for x in range(n) if comps[a_]>>x&1 for y in range(n) if comps[b_]>>y&1]
                    s.add_clause(cl); added+=1
    if added==0:
        # Hamiltonian cycle through vertex 0: exact DP
        dp=[0]*(1<<n); dp[1]=1
        for m in range(3,1<<n,2):
            ee=0; mm=m&~1
            while mm:
                vb=mm&-mm; v=vb.bit_length()-1; mm^=vb
                pm=m^vb
                if dp[pm]&adj[v]: ee|=vb
            dp[m]=ee
        ends=dp[full]&adj[0]
        if ends:
            cycs=[]
            e2=ends
            while e2 and len(cycs)<6:
                vb=e2&-e2; e2^=vb; v=vb.bit_length()-1; m=full; p=[v]
                while m!=1:
                    m^=1<<v; c=dp[m]&adj[v]; v=(c&-c).bit_length()-1; p.append(v)
                cycs.append(p)
            for p in cycs:
                key=[(p[k],p[(k+1)%n]) for k in range(n)]
                s.add_clause([-E(a,b) for a,b in key]); added+=1
    if added==0:
        print("FOUND n=%d it=%d"%(n,it)); 
        for v in range(n): print(v,[w for w in range(n) if adj[v]>>w&1])
        sys.stdout.flush(); break
    if it%20==0: print("it",it,"%.0fs"%(time.time()-t0),flush=True)
