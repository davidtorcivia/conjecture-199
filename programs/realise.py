# Realise the surviving "collapse" cells of the structure-free split-graph programme as actual graphs.
# Cell (kappa, k, m): k x m 0/1 matrix, every row sum <= M = m-1-kappa, pairwise row symmetric difference <= kappa,
# every column sum >= kappa.  (Then the split graph has connectivity >= kappa and largest induced tree <= kappa+2.)
# For each realisation: bipartite Bondy-Chvatal closure of the dummy graph B_d, and a Hamiltonian path search.
import sys, random, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def model(kap,k,m,rowmax=None):
    M=m-1-kap if rowmax is None else rowmax
    a=[[u*m+x+1 for x in range(m)] for u in range(k)]; top=k*m; cls=[]
    def card(lits,bound,atmost=True):
        nonlocal top
        if atmost:
            if bound>=len(lits): return
            enc=CardEnc.atmost(lits=lits,bound=bound,top_id=top,encoding=EncType.seqcounter)
        else:
            enc=CardEnc.atleast(lits=lits,bound=bound,top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv); cls.extend(enc.clauses)
    for u in range(k): card(a[u],M)
    for x in range(m): card([a[u][x] for u in range(k)],kap,atmost=False)
    for u in range(k):
        for v in range(u+1,k):
            ds=[]
            for x in range(m):
                top+=1; d=top; ds.append(d)
                cls.append([-a[u][x],a[v][x],d]); cls.append([a[u][x],-a[v][x],d])
            card(ds,kap)
    return a,cls,top
def closure_and_ham(kap,k,m,rows,tries=3000):
    # rows: list of sets of columns.  B_d: X = I (m) + dummies (c+1),  Y = K (k) + z;  n = k+1 per side
    c=k-m; n=k+1
    X=list(range(m+c+1)); Y=list(range(k+1))
    adj=[[False]*(k+1) for _ in X]
    for u in range(k):
        for x in rows[u]: adj[x][u]=True
    for x in range(m): adj[x][k]=True
    for d in range(m,m+c+1):
        for y in Y: adj[d][y]=True
    base=[r[:] for r in adj]
    dx=[sum(r) for r in adj]; dy=[sum(adj[x][y] for x in X) for y in Y]
    slack=[]   # degree-sum deficiency n+1-(d(x)+d(y)) over non-adjacent pairs, before closure
    for x in X:
        for y in Y:
            if not adj[x][y]: slack.append(n+1-dx[x]-dy[y])
    ch=True
    while ch:
        ch=False
        for x in X:
            for y in Y:
                if not adj[x][y] and dx[x]+dy[y]>=n+1:
                    adj[x][y]=True; dx[x]+=1; dy[y]+=1; ch=True
    complete=all(all(r) for r in adj)
    # Hamiltonian path in the split graph itself (Warnsdorff with random tie-breaks)
    N=k+m; g=[set() for _ in range(N)]     # 0..k-1 clique, k..k+m-1 independent
    for u in range(k):
        for v in range(k):
            if u!=v: g[u].add(v)
        for x in rows[u]: g[u].add(k+x); g[k+x].add(u)
    found=False
    for t in range(tries):
        v=random.randrange(N); path=[v]; used=[False]*N; used[v]=True
        while True:
            nb=[w for w in g[path[-1]] if not used[w]]
            if not nb: break
            w=min(nb,key=lambda w:(w<k, sum(1 for z in g[w] if not used[z]), random.random()))
            path.append(w); used[w]=True
        if len(path)==N: found=True; break
    return complete,(min(slack) if slack else None, max(slack) if slack else None, sum(1 for s in slack if s==1), len(slack)),found
if __name__=="__main__":
    kap,k,m=map(int,sys.argv[1:4]); want=int(sys.argv[4]) if len(sys.argv)>4 else 20
    random.seed(kap*10000+k*100+m)
    t0=time.time(); a,cls,top=model(kap,k,m)
    S=Cadical153(bootstrap_with=cls)
    got=0; stalled=0; nonham=0; uns=0; attempts=0
    while got<want and attempts<want*6:
        attempts+=1
        # diversify: fix a random 8% of the entries
        asm=[]
        if attempts>1:
            for u in range(k):
                for x in range(m):
                    if random.random()<0.08: asm.append(a[u][x] if random.random()<0.4 else -a[u][x])
        if not S.solve(assumptions=asm):
            if attempts==1: print("kappa=%d (k,m)=(%d,%d): NOT REALISABLE (UNSAT, %.0fs)"%(kap,k,m,time.time()-t0),flush=True); sys.exit()
            uns+=1; continue
        mod=S.get_model(); rows=[set(x for x in range(m) if mod[a[u][x]-1]>0) for u in range(k)]
        assert all(len(r)<=m-1-kap for r in rows) and all(len(r1^r2)<=kap for r1,r2 in itertools.combinations(rows,2))
        cols=[sum(1 for r in rows if x in r) for x in range(m)]; assert min(cols)>=kap
        comp,sl,found=closure_and_ham(kap,k,m,rows)
        got+=1; stalled+=(not comp); nonham+=(not found)
        if got==1: print("kappa=%d (k,m)=(%d,%d): realisable (first solution %.0fs); row sizes %s, column sums %s"%(kap,k,m,time.time()-t0,sorted(set(len(r) for r in rows)),sorted(set(cols))),flush=True)
        if not found: print("   NO HAMILTONIAN PATH FOUND BY HEURISTIC:",[sorted(r) for r in rows],flush=True)
        if not comp: print("   closure stalls: deficiency (n+1 - degree sum) over non-adjacent pairs min %s max %s; pairs at deficiency 1: %d of %d; path found: %s"%(sl[0],sl[1],sl[2],sl[3],found),flush=True)
    print("kappa=%d (k,m)=(%d,%d): %d realisations; closure incomplete in %d; heuristic found no Hamiltonian path in %d  (%.0fs)"%(kap,k,m,got,stalled,nonham,time.time()-t0),flush=True)
