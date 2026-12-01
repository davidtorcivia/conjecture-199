# "Link-Hall" condition for split graphs (clique K with rows R_u subset of I, |I| = m).
# For X subset of I let nu(X) = largest number of edges of a linear forest on X whose edges are assigned to distinct clique
# vertices u with both ends in R_u.  Necessary for a Hamiltonian path:  |N(X)| + nu(X) >= 2|X| - 2  for every non-empty X.
# Question: is it also sufficient?  Exhaustive over all split graphs with given (k, m) (rows up to order), no hypothesis.
import sys, itertools
def pc(x): return bin(x).count("1")
def traceable(adj,n):
    full=(1<<n)-1; reach=[0]*(1<<n)
    for v in range(n): reach[1<<v]=1<<v
    for S in range(1,full):
        r=reach[S]
        if not r: continue
        nbs=0
        while r:
            v=(r&-r).bit_length()-1; r&=r-1; nbs|=adj[v]
        nbs&=~S
        while nbs:
            w=(nbs&-nbs).bit_length()-1; nbs&=nbs-1
            reach[S|1<<w]|=1<<w
    return reach[full]!=0
def nu(rows,X,m):
    # max rainbow linear forest on X: search over edge sets
    xs=[i for i in range(m) if X>>i&1]
    pairs=[(a,b) for a,b in itertools.combinations(xs,2)]
    rowsX=[r&X for r in rows if pc(r&X)>=2]
    best=0
    deg=[0]*m; comp=list(range(m))
    def find(a):
        while comp[a]!=a: a=comp[a]
        return a
    def go(i,cnt,used):
        nonlocal best
        if cnt>best: best=cnt
        if i==len(rowsX) or cnt+len(rowsX)-i<=best: return
        r=rowsX[i]
        go(i+1,cnt,used)                       # row not used as a link inside X
        vs=[v for v in xs if r>>v&1 and deg[v]<2]
        for a,b in itertools.combinations(vs,2):
            ra,rb=find(a),find(b)
            if ra==rb: continue
            deg[a]+=1; deg[b]+=1; comp[ra]=rb
            go(i+1,cnt+1,used)
            deg[a]-=1; deg[b]-=1; comp[ra]=ra
    go(0,0,0)
    return best
def linkhall(rows,m):
    for X in range(1,1<<m):
        N=sum(1 for r in rows if r&X)
        if N>=2*pc(X)-2: continue
        if N+nu(rows,X,m)<2*pc(X)-2: return X
    return None
for arg in sys.argv[1:]:
    k,m=[int(v) for v in arg.split(',')]
    tot=0; nont=0; bad=[]
    for rows in itertools.combinations_with_replacement(range(1<<m),k):
        col=[sum(r>>x&1 for r in rows) for x in range(m)]
        if min(col)==0: continue
        n=k+m; adj=[0]*n
        for u in range(k):
            adj[u]|=((1<<k)-1)&~(1<<u)
            for x in range(m):
                if rows[u]>>x&1: adj[u]|=1<<(k+x); adj[k+x]|=1<<u
        tot+=1
        t=traceable(adj,n); lh=linkhall(rows,m)
        assert not (t and lh is not None),("necessity fails",rows)
        if not t:
            nont+=1
            if lh is None: bad.append(rows)
    print("k=%d m=%d: split graphs %d, non-traceable %d, non-traceable but link-Hall holds: %d %s"%(k,m,tot,nont,len(bad),[[bin(r)[2:].zfill(m) for r in b] for b in bad[:4]]),flush=True)
