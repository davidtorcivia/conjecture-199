# satsub2.py BASE K [--force v] [--enum N] [--maxit N] [--out file] [--seed s] [--reg]
# CEGAR/SAT search over ALL spanning subgraphs G of a triangle-free base graph B such that
#   every degree is in {K, K+1}  (with --reg: exactly K;  with --force v: deg(v) = K+1),
#   G has no induced tree on K+3 vertices.
# UNSAT => no such subgraph exists at all (connected or not, bipartite or not), hence no TFN graph with kappa=K inside B
# (a TFN graph with kappa=K has delta>=K, Delta<=K+1, and no induced tree on K+3 vertices).
# BASE: "A<j>x<t>" (balanced blow-up of Andrasfai(j)) or "A<j>w<w0,w1,...>" (weights per base vertex).
# Solutions are post-checked (connected, non-bipartite, kappa==K by max-flow) and written in line format; blocked; search continues.
import sys, itertools, time, random, argparse
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
sys.path.insert(0,'prev')
from lib import andrasfai, blowup, blowup_w, edges, bits, popc, is_conn_mask, is_bipartite, kappa, alpha
ap=argparse.ArgumentParser(); ap.add_argument('base'); ap.add_argument('k',type=int); ap.add_argument('--force',type=int,default=-1)
ap.add_argument('--enum',type=int,default=1); ap.add_argument('--maxit',type=int,default=10**9); ap.add_argument('--out',default=None)
ap.add_argument('--seed',type=int,default=1); ap.add_argument('--reg',action='store_true'); ap.add_argument('--tlimit',type=float,default=1e18)
a=ap.parse_args(); random.seed(a.seed); k=a.k; base=a.base
if 'x' in base: j,t=base[1:].split('x'); B=blowup(andrasfai(int(j)),int(t))
else: j,w=base[1:].split('w'); B=blowup_w(andrasfai(int(j)),list(map(int,w.split(','))))
n=len(B); E=edges(B); var={e:i+1 for i,e in enumerate(E)}; top=len(E)
def V(x,y):
    if x>y: x,y=y,x
    return var.get((x,y))
s=Cadical153()
for v in range(n):
    lits=[V(v,u) for u in bits(B[v])]
    lo_=k+1 if v==a.force else k; hi_=k if (a.reg and v!=a.force) else k+1
    if len(lits)<lo_: print("UNSAT (trivially: base degree %d < %d at vertex %d) base=%s k=%d"%(len(lits),lo_,v,base,k)); sys.exit(0)
    c=CardEnc.atleast(lits=lits,bound=lo_,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
    if len(lits)>hi_:
        c=CardEnc.atmost(lits=lits,bound=hi_,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
        for cl in c.clauses: s.add_clause(cl)
target=k+3
def find_trees(adj,limit=30):
    res=[]; seenT=set()
    def rec(T,once,twice,excl,size):
        if size>=target:
            if T not in seenT: seenT.add(T); res.append(T)
            return len(res)>=limit
        cand=once&~twice&~T&~excl; ex=excl; cl=list(bits(cand)); random.shuffle(cl)
        for v in cl:
            av=adj[v]
            if rec(T|(1<<v),once|av,twice|(once&av),ex,size+1): return True
            ex|=1<<v
            if len(res)>0 and random.random()<0.5: return False
        return False
    starts=list(range(n)); random.shuffle(starts); ex0=0
    for r in starts:
        if rec(1<<r,adj[r],0,ex0,1): break
        ex0|=1<<r
    return res
it=0; t0=time.time(); ntree=0; nsol=0; nmember=0; full=(1<<n)-1; out=open(a.out,'a') if a.out else None
status="STOPPED(maxit)"
while it<a.maxit:
    if time.time()-t0>a.tlimit: status="STOPPED(time limit)"; break
    it+=1
    if not s.solve(): status="UNSAT(exhausted)"; break
    model=s.get_model(); adj=[0]*n
    for (x,y),z in var.items():
        if model[z-1]>0: adj[x]|=1<<y; adj[y]|=1<<x
    trees=find_trees(adj)
    if trees:
        for T in trees:
            vs=list(bits(T)); cl=[]
            for x,y in itertools.combinations(vs,2):
                z=V(x,y)
                if z is None: continue
                cl.append(-z if adj[x]>>y&1 else z)
            s.add_clause(cl); ntree+=1
        if it%2000==0: print("it",it,"trees",ntree,"sols",nsol,"%.0fs"%(time.time()-t0),flush=True)
        continue
    nsol+=1
    conn=is_conn_mask(adj,full); bip=is_bipartite(adj) if conn else None; kap=kappa(adj) if conn else 0
    degs=sorted(set(popc(x) for x in adj)); mem = conn and not bip and kap==k
    if mem: nmember+=1
    print("SOLUTION %d base=%s k=%d n=%d it=%d %.0fs: connected=%s bip=%s kappa=%d degs=%s TFNmember(kappa==k)=%s"%(nsol,base,k,n,it,time.time()-t0,conn,bip,kap,degs,mem),flush=True)
    if out and mem:
        Eg=[(x,y) for (x,y) in E if adj[x]>>y&1]
        out.write("%s_k%d%s_s%d_%d %d %d %s\n"%(base.replace(',','.'),k,("f%d"%a.force if a.force>=0 else ""),a.seed,nsol,n,len(Eg)," ".join("%d %d"%e for e in Eg))); out.flush()
    s.add_clause([z for (x,y),z in var.items() if not adj[x]>>y&1]+[-z for (x,y),z in var.items() if adj[x]>>y&1])
    if nsol>=a.enum: status="STOPPED(enum limit)"; break
print("RESULT base=%s k=%d n=%d force=%d reg=%s: %s after %d iterations, %d tree clauses, %d solutions (%d TFN members), %.0fs"%(base,k,n,a.force,a.reg,status,it,ntree,nsol,nmember,time.time()-t0),flush=True)
