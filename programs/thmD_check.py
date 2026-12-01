# Brute-force check of Theorem D on random split graphs: non-traceable (m <= k)  =>  exists tau with (i) and (ii).
import random, itertools
def traceable(k,m,rows):
    n=k+m; adj=[0]*n
    for u in range(k):
        for v in range(k):
            if u!=v: adj[u]|=1<<v
        for x in range(m):
            if rows[u]>>x&1: adj[u]|=1<<(k+x); adj[k+x]|=1<<u
    full=(1<<n)-1; reach=[0]*(1<<n)
    for v in range(n): reach[1<<v]|=1<<v
    for S in range(1,1<<n):
        r=reach[S]
        while r:
            v=(r&-r).bit_length()-1; r&=r-1
            nb=adj[v]&~S
            while nb:
                w=(nb&-nb).bit_length()-1; nb&=nb-1
                reach[S|1<<w]|=1<<w
    return reach[full]!=0
random.seed(7); nontr=0; viol=0; tot=0
for trial in range(6000):
    k=random.randint(3,7); m=random.randint(2,k)
    p=random.choice([0.3,0.45,0.6])
    rows=[sum(1<<x for x in range(m) if random.random()<p) for u in range(k)]
    col=[sum(rows[u]>>x&1 for u in range(k)) for x in range(m)]
    if min(col)==0: continue
    tot+=1
    if traceable(k,m,rows): continue
    nontr+=1; w=[bin(r).count("1") for r in rows]; ks=min(col)
    ok=any(sum(1 for c in col if c<=tau)>=tau+1 and sum(1 for x in w if x<=m-1-tau)>=k-tau for tau in range(ks,m))
    if not ok: viol+=1; print("VIOLATION",k,m,rows)
print("graphs",tot,"non-traceable",nontr,"violations of Theorem D",viol)
