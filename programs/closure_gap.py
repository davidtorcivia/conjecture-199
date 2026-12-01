# Question CL: for a split graph (clique K, |K| = k; independent I, |I| = m <= k) with tree(G) <= kappa(G)+2, take the dummy graph
# B_d (balanced bipartite, n = k+1 per side) and its Bondy-Chvatal closure (join non-adjacent x,y with d(x)+d(y) >= n+1).
# gap := n - sigma_{1,1}(closure)   (closure complete: gap = None).  gap <= 0  =>  Ferrara-Jacobson-Powell applies  =>  traceable.
# Part 1: exhaustive over small (k, m).   Rows are bitmasks over I.
import sys, itertools
def pc(x): return bin(x).count("1")
def hyp(k,m,rows):
    col=[sum(r>>x&1 for r in rows) for x in range(m)]
    kap=min(col)
    if kap==0: return None
    t=max(max(pc(r) for r in rows)+1, max((pc(a^b) for a,b in itertools.combinations(rows,2)),default=0)+2)
    return kap if t<=kap+2 else None
def gap(k,m,rows):
    c=k-m; n=k+1
    # X: I-vertices 0..m-1 then dummies; Y: K 0..k-1 then z
    adj=[[bool(rows[u]>>x&1) for u in range(k)]+[True] for x in range(m)]
    dx=[sum(a) for a in adj]; dy=[pc(rows[u])+c+1 for u in range(k)]
    ch=True
    while ch:
        ch=False
        for x in range(m):
            ax=adj[x]
            for u in range(k):
                if not ax[u] and dx[x]+dy[u]>=n+1: ax[u]=True; dx[x]+=1; dy[u]+=1; ch=True
    g=None
    for x in range(m):
        for u in range(k):
            if not adj[x][u]:
                v=n-dx[x]-dy[u]
                if g is None or v>g: g=v
    return g
if __name__=="__main__":
    from collections import Counter
    for a in sys.argv[1:]:
        k,m=[int(v) for v in a.split(',')]; cnt=Counter(); ex={}
        for rows in itertools.combinations_with_replacement(range(1<<m),k):
            kap=hyp(k,m,rows)
            if kap is None: continue
            g=gap(k,m,rows); cnt[g]+=1
            if g is not None and g>=1 and g not in ex: ex[g]=(kap,rows)
        print("k=%d m=%d: graphs with the hypothesis %d; gap distribution (None = closure complete) %s; examples with gap >= 1: %s"%(k,m,sum(cnt.values()),dict(cnt),ex),flush=True)
