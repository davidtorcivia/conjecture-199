# satsearch.py k n [slack] : search for connected triangle-free NON-bipartite graph on n vertices with
#   min degree >= k, an independent set of size k+2 (vertices 0..k+1), no induced tree on k+3+slack vertices.
# CEGAR: lazy clauses for induced trees, bipartitions, disconnections.  (delta-version of TF; kappa not imposed.)
import sys, itertools, time, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
k=int(sys.argv[1]); n=int(sys.argv[2]); slack=int(sys.argv[3]) if len(sys.argv)>3 else 0
maxdepth=int(sys.argv[4]) if len(sys.argv)>4 else 99
mode=sys.argv[5] if len(sys.argv)>5 else 'all'
nI=k+2; target=k+3+slack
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
for v in range(n):
    lits=[V(v,u) for u in range(n) if u!=v and V(v,u)]
    c=CardEnc.atleast(lits=lits,bound=k,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
    c=CardEnc.atmost(lits=lits,bound=k+1+slack,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
s.add_clause([V(nI,nI+1)])   # G - I has an edge (necessary for non-bipartite); wlog these two
# mild symmetry breaking: degrees into I of vertex nI >= that of nI+1 is not obviously wlog with card enc; skip
def popc(x): return bin(x).count("1")
def find_trees(adj,target,limit=40):
    res=[]; seenT=set()
    def rec(T,once,twice,excl,size,depth):
        if size>=target:
            if T not in seenT: seenT.add(T); res.append(T)
            return len(res)>=limit
        cand=once&~twice&~T&~excl; ex=excl
        cl=[]
        while cand:
            v=(cand&-cand).bit_length()-1; cand&=cand-1
            # parent = unique nbr in T
            p=(adj[v]&T).bit_length()-1
            if depth[p]+1<=maxdepth: cl.append((v,depth[p]+1))
        random.shuffle(cl)
        for v,dv in cl:
            a=adj[v]; depth[v]=dv
            if rec(T|(1<<v),once|a,twice|(once&a),ex,size+1,depth): return True
            ex|=1<<v
            if len(res)>0 and random.random()<0.5: return False
        return False
    starts=list(range(n)); random.shuffle(starts)
    for r in starts:
        depth=[0]*n
        if rec(1<<r,adj[r],0,0,1,depth): break
    return res
def comp(adj,v):
    seen=1<<v; fr=seen
    while fr:
        x=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[x]&~seen; seen|=nb; fr|=nb
    return seen
def bipartition(adj):
    col=[-1]*n; col[0]=0; st=[0]
    while st:
        v=st.pop(); a=adj[v]
        while a:
            w=(a&-a).bit_length()-1; a&=a-1
            if col[w]<0: col[w]=1-col[v]; st.append(w)
            elif col[w]==col[v]: return None
    return col
it=0; t0=time.time(); ntree=0; nbip=0; ncon=0
full=(1<<n)-1
while True:
    it+=1
    if not s.solve():
        print("UNSAT k=%d n=%d slack=%d after %d iterations (%d tree clauses, %d bip, %d conn) %.0fs"%(k,n,slack,it,ntree,nbip,ncon,time.time()-t0)); break
    model=s.get_model(); 
    adj=[0]*n
    for (a,b),x in var.items():
        if model[x-1]>0: adj[a]|=1<<b; adj[b]|=1<<a
    C=comp(adj,0)
    if C!=full:
        cl=[V(a,b) for a in range(n) if C>>a&1 for b in range(n) if not C>>b&1 and V(a,b)]
        s.add_clause(cl); ncon+=1; continue
    trees=find_trees(adj,target)
    if trees:
        for T in trees:
            vs=[v for v in range(n) if T>>v&1]; cl=[]
            for a,b in itertools.combinations(vs,2):
                x=V(a,b)
                if x is None: continue
                cl.append(-x if adj[a]>>b&1 else x)
            s.add_clause(cl); ntree+=1
        if it%500==0: print("it",it,"trees",ntree,"bip",nbip,"t=%.0fs"%(time.time()-t0),flush=True)
        continue
    col=bipartition(adj)
    if col is not None:
        cl=[V(a,b) for a in range(n) for b in range(a+1,n) if col[a]==col[b] and V(a,b)]
        s.add_clause(cl); nbip+=1; continue
    print("FOUND k=%d n=%d slack=%d"%(k,n,slack)); 
    for v in range(n): print(v,[w for w in range(n) if adj[v]>>w&1])
    sys.path.insert(0,'.'); from lib import g6_encode; print(g6_encode(adj)); break
