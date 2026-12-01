# localsat.py k coreI coreExtra nmax [seed]
# LOCAL problem: triangle-free graph H, no induced tree on k+3 vertices, independent set I={0..k+1},
# edge uv (u=k+2, v=k+3) outside I.  Core C = {u,v} + first `coreI` vertices of I (which are required NON-adjacent to u,v if flag)
# Core vertices have degree >= k in H.  Every vertex outside I+C is adjacent to a core vertex or is absent (isolated).
# UNSAT for nmax >= |I|+2+ (k+1)*|C|  (all possible neighbours)  ==> no counterexample to TF(delta-version) for this k.
import sys, itertools, time, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
k=int(sys.argv[1]); coreI=int(sys.argv[2]); nmax=int(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 1
random.seed(seed)
nI=k+2; u=nI; v=nI+1; n=nmax; target=k+3
core=[u,v]+list(range(coreI))
var={}; cnt=0
for a in range(n):
    for b in range(a+1,n):
        if b<nI: continue
        cnt+=1; var[(a,b)]=cnt
def V(a,b):
    if a>b: a,b=b,a
    return var.get((a,b))
top=cnt
s=Cadical153()
for a,b,c in itertools.combinations(range(n),3):
    x,y,z=V(a,b),V(a,c),V(b,c)
    if x and y and z: s.add_clause([-x,-y,-z])
for w in range(n):
    lits=[V(w,t) for t in range(n) if t!=w and V(w,t)]
    if w in core:
        c=CardEnc.atleast(lits=lits,bound=k,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
        for cl in c.clauses: s.add_clause(cl)
    c=CardEnc.atmost(lits=lits,bound=k+1,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
s.add_clause([V(u,v)])
for r in range(coreI):
    s.add_clause([-V(r,u)]); s.add_clause([-V(r,v)])
# presence
ext=[p for p in range(nI+2,n)]
pres={}
for p in ext:
    top+=1; pres[p]=top
    cl=[V(p,c) for c in core]
    s.add_clause([-pres[p]]+cl)
    for c in core: s.add_clause([-V(p,c),pres[p]])
    for q in range(n):
        if q!=p and V(p,q): s.add_clause([-V(p,q),pres[p]])
for i in range(len(ext)-1):
    s.add_clause([-pres[ext[i+1]],pres[ext[i]]])
def find_trees(adj,target,limit=30):
    res=[]; seenT=set()
    def rec(T,once,twice,excl,size):
        if size>=target:
            if T not in seenT: seenT.add(T); res.append(T)
            return len(res)>=limit
        cand=once&~twice&~T&~excl; ex=excl
        cl=[]
        while cand:
            w=(cand&-cand).bit_length()-1; cand&=cand-1; cl.append(w)
        random.shuffle(cl)
        for w in cl:
            a=adj[w]
            if rec(T|(1<<w),once|a,twice|(once&a),ex,size+1): return True
            ex|=1<<w
            if len(res)>0 and random.random()<0.6: return False
        return False
    ex0=0
    starts=list(range(n)); random.shuffle(starts)
    for r in starts:
        if adj[r]==0: continue
        if rec(1<<r,adj[r],0,ex0,1): break
        ex0|=1<<r
    return res
it=0; t0=time.time(); ntree=0
while True:
    it+=1
    if not s.solve():
        print("UNSAT local k=%d core=%s nmax=%d after %d iterations (%d tree clauses) %.0fs"%(k,core,n,it,ntree,time.time()-t0)); break
    model=s.get_model()
    adj=[0]*n
    for (a,b),x in var.items():
        if model[x-1]>0: adj[a]|=1<<b; adj[b]|=1<<a
    trees=find_trees(adj,target)
    if trees:
        for T in trees:
            vs=[w for w in range(n) if T>>w&1]; cl=[]
            for a,b in itertools.combinations(vs,2):
                x=V(a,b)
                if x is None: continue
                cl.append(-x if adj[a]>>b&1 else x)
            s.add_clause(cl); ntree+=1
        if it%1000==0: print("it",it,"trees",ntree,"t=%.0fs"%(time.time()-t0),flush=True)
        continue
    print("SAT local k=%d core=%s nmax=%d it=%d %.0fs"%(k,core,n,it,time.time()-t0))
    for w in range(n):
        if adj[w]: print(w,[t for t in range(n) if adj[w]>>t&1])
    break
