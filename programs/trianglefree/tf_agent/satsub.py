# satsub.py base k [maxit]: search spanning subgraphs G of a triangle-free base graph B with min degree >= k,
# no induced tree on k+3 vertices, non-bipartite, connected, and alpha(G) >= k+2 (guaranteed if alpha(B) >= k+2).
# base: "A<j>x<t>" = Andrasfai(j) blown up by t.   Reports kappa, alpha, tree of any graph found.
import sys, itertools, time, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from lib import *
base=sys.argv[1]; k=int(sys.argv[2]); maxit=int(sys.argv[3]) if len(sys.argv)>3 else 10**9
j,t=base[1:].split('x'); B=blowup(andrasfai(int(j)),int(t)); n=len(B)
assert alpha(B)>=k+2, "base alpha too small"
E=edges(B); var={e:i+1 for i,e in enumerate(E)}; top=len(E)
def V(a,b):
    if a>b: a,b=b,a
    return var.get((a,b))
s=Cadical153()
for v in range(n):
    lits=[V(v,u) for u in bits(B[v])]
    c=CardEnc.atleast(lits=lits,bound=k,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
    c=CardEnc.atmost(lits=lits,bound=k+1,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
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
            a=adj[v]
            if rec(T|(1<<v),once|a,twice|(once&a),ex,size+1): return True
            ex|=1<<v
            if len(res)>0 and random.random()<0.5: return False
        return False
    starts=list(range(n)); random.shuffle(starts); ex0=0
    for r in starts:
        if rec(1<<r,adj[r],0,ex0,1): break
        ex0|=1<<r
    return res
it=0; t0=time.time(); ntree=0; nother=0; full=(1<<n)-1
while it<maxit:
    it+=1
    if not s.solve():
        print("UNSAT base=%s k=%d n=%d after %d iterations (%d tree clauses, %d other) %.0fs"%(base,k,n,it,ntree,nother,time.time()-t0)); break
    model=s.get_model(); adj=[0]*n
    for (a,b),x in var.items():
        if model[x-1]>0: adj[a]|=1<<b; adj[b]|=1<<a
    trees=find_trees(adj)
    if trees:
        for T in trees:
            vs=list(bits(T)); cl=[]
            for a,b in itertools.combinations(vs,2):
                x=V(a,b)
                if x is None: continue      # non-edge of base: always absent
                cl.append(-x if adj[a]>>b&1 else x)
            s.add_clause(cl); ntree+=1
        if it%2000==0: print("it",it,"trees",ntree,"%.0fs"%(time.time()-t0),flush=True)
        continue
    if not is_conn_mask(adj,full) or is_bipartite(adj):
        # block this exact graph's complement-edge pattern weakly: require some currently-absent base edge
        s.add_clause([x for (a,b),x in var.items() if not adj[a]>>b&1]); nother+=1; continue
    kap=kappa(adj); al=alpha(adj)
    print("FOUND base=%s k=%d n=%d it=%d %.0fs: kappa=%d alpha=%d degs=%s tree=%d g6=%s"%(base,k,n,it,time.time()-t0,kap,al,sorted(set(popc(a) for a in adj)),tree_number(adj),g6_encode(adj) if n<=62 else ''),flush=True)
    print(" removed edges:",[(a,b) for (a,b) in E if not adj[a]>>b&1])
    if kap>=k: break
    s.add_clause([x for (a,b),x in var.items() if not adj[a]>>b&1]+[-x for (a,b),x in var.items() if adj[a]>>b&1]); nother+=1
