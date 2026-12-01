# Theorem D+ (one below the closure threshold), brute-force check on random split graphs with m <= k:
# IF  (Hall) for every proper nonempty A of K: #{x in I : N(x) subset of A} <= |A|      [this is c(G-A) <= |A|+1]
# AND every non-adjacent pair u in K, x in I has d_I(u) + d_K(x) >= m-1
# THEN G is traceable.
import random, itertools
exec(open('thmD_check.py').read().split("random.seed")[0])
random.seed(5); tot=0; hyp=0; viol=0; byk={}
for trial in range(200000):
    k=random.randint(3,7); m=random.randint(2,k); p=random.choice([0.4,0.5,0.6,0.7,0.8])
    rows=[sum(1<<x for x in range(m) if random.random()<p) for u in range(k)]
    col=[sum(rows[u]>>x&1 for u in range(k)) for x in range(m)]; w=[bin(r).count("1") for r in rows]
    if min(col)==0: continue
    if any(not rows[u]>>x&1 and w[u]+col[x]<m-1 for u in range(k) for x in range(m)): continue
    if all(w[u]+col[x]>=m for u in range(k) for x in range(m) if not rows[u]>>x&1): continue     # closure already complete: not the new case
    cm=[sum(1<<u for u in range(k) if rows[u]>>x&1) for x in range(m)]
    hall=all(sum(1 for x in range(m) if cm[x]&~A==0)<=bin(A).count("1") for A in range(1,(1<<k)-1))
    tot+=1
    if not hall: continue
    hyp+=1; byk[k]=byk.get(k,0)+1
    if not traceable(k,m,rows): viol+=1; print("VIOLATION",k,m,rows)
print("borderline graphs",tot,"with Hall",hyp,byk,"violations",viol)
