# Exhaustive check of Theorem D+ for small sizes: all split graphs with given (k, m), m <= k.
import sys, itertools
exec(open('thmD_check.py').read().split("random.seed")[0])
def run(k,m):
    hyp=0; viol=[]
    for rows in itertools.product(range(1<<m),repeat=k):
        if any(rows[i]>rows[i+1] for i in range(k-1)): continue          # rows sorted: clique vertices are interchangeable
        col=[sum(r>>x&1 for r in rows) for x in range(m)]
        if min(col)==0: continue
        w=[bin(r).count("1") for r in rows]
        if any(not rows[u]>>x&1 and w[u]+col[x]<m-1 for u in range(k) for x in range(m)): continue
        cm=[sum(1<<u for u in range(k) if rows[u]>>x&1) for x in range(m)]
        if not all(sum(1 for x in range(m) if cm[x]&~A==0)<=bin(A).count("1") for A in range(1,(1<<k)-1)): continue
        hyp+=1
        if not traceable(k,m,list(rows)): viol.append(rows)
    print("k=%d m=%d: graphs satisfying the hypotheses (up to row order) %d, non-traceable %d %s"%(k,m,hyp,len(viol),viol[:5]),flush=True)
for a in sys.argv[1:]:
    k,m=[int(v) for v in a.split(',')]; run(k,m)
