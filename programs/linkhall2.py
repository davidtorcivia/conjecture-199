# Link-Hall in the dummy graph B_d (handles path ends and unused clique vertices correctly).
# Split graph with clique K (rows R_u), independent I, m <= k.  X-side = I + (k+1-m) dummies, Y-side = K + z;
# row of u = R_u + all dummies, row of z = everything.  G traceable <=> B_d Hamiltonian.
# Necessary: for every non-empty proper subset X' of the X-side:  |N(X')| + nu(X') >= 2|X'|,
# nu(X') = max number of edges of a linear forest on X' with edges assigned to distinct rows containing both ends.
# Is it sufficient?   Exhaustive over all split graphs with given (k, m).
import sys, itertools
exec(open('linkhall.py').read().split("def linkhall")[0])
def lh2(rows,k,m):
    c=k-m; nx=k+1
    D=((1<<(c+1))-1)<<m
    R=[r|D for r in rows]+[(1<<nx)-1]
    for X in range(1,(1<<nx)-1):
        N=sum(1 for r in R if r&X)
        if N>=2*pc(X): continue
        if N+nu(R,X,nx)<2*pc(X): return X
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
        t=traceable(adj,n); l=lh2(rows,k,m)
        assert not (t and l is not None),("necessity fails",rows,l)
        if not t:
            nont+=1
            if l is None: bad.append(rows)
    print("k=%d m=%d: split graphs %d, non-traceable %d, non-traceable but link-Hall (dummy graph) holds: %d %s"%(k,m,tot,nont,len(bad),[[bin(r)[2:].zfill(m) for r in b] for b in bad[:4]]),flush=True)
