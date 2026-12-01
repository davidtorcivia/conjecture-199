# Transposition duality: split graph G (clique K, k; independent I, m <= k) is traceable  iff  G^T is traceable, where
# G^T has clique I + (k-m) new vertices adjacent to all of K, independent set K, same K-I adjacency.
import random
exec(open('thmD_check.py').read().split("random.seed")[0])
random.seed(3); tot=0; bad=0; nt=0
for trial in range(3000):
    k=random.randint(2,6); m=random.randint(1,k); p=random.choice([0.25,0.4,0.55,0.7])
    rows=[sum(1<<x for x in range(m) if random.random()<p) for u in range(k)]
    t1=traceable(k,m,rows)
    # G^T: clique side = I + (k-m) pads (size k), independent side = K (size k); "rows" of G^T are indexed by clique vertices
    rowsT=[sum(1<<u for u in range(k) if rows[u]>>x&1) for x in range(m)]+[(1<<k)-1]*(k-m)
    t2=traceable(k,k,rowsT)
    tot+=1; nt+=(not t1); bad+=(t1!=t2)
print("graphs",tot,"non-traceable",nt,"disagreements",bad)
