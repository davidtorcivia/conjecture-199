# srg.py: triangle-free strongly regular graphs from the extended binary Golay code: Gewirtz (56,10,0,2), M22 (77,16,0,4), Higman-Sims (100,22,0,6)
import itertools
from gen import line
g=[11,10,6,5,4,2,0]            # generator polynomial x^11+x^10+x^6+x^5+x^4+x^2+1 of the [23,12] Golay code
rows=[]
for s in range(12):
    v=0
    for e in g: v|=1<<(e+s)
    rows.append(v)
code=set()
for m in range(1<<12):
    v=0
    for i in range(12):
        if m>>i&1: v^=rows[i]
    if bin(v).count('1')%2: v|=1<<23    # parity bit
    code.add(v)
oct=[v for v in code if bin(v).count('1')==8]; assert len(oct)==759
hex_=[frozenset(i for i in range(2,24) if v>>i&1) for v in oct if v&3==3]; assert len(hex_)==77 and all(len(h)==6 for h in hex_)
def srg_check(n,E,k,lam,mu):
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    assert all(len(a)==k for a in adj)
    for a in range(n):
        for b in range(a+1,n):
            c=len(adj[a]&adj[b]); assert c==(lam if b in adj[a] else mu)
# M22 graph
E=[(i,j) for i in range(77) for j in range(i+1,77) if not hex_[i]&hex_[j]]; srg_check(77,E,16,0,4); print(line("M22graph",77,E))
# Gewirtz: blocks avoiding point 2
idx=[i for i in range(77) if 2 not in hex_[i]]; assert len(idx)==56
E=[(a,b) for a in range(56) for b in range(a+1,56) if not hex_[idx[a]]&hex_[idx[b]]]; srg_check(56,E,10,0,2); print(line("Gewirtz",56,E))
# Higman-Sims: 0 = infinity, 1..22 points, 23..99 blocks
E=[(0,1+p) for p in range(22)]+[(1+p-2,23+i) for i in range(77) for p in hex_[i]]+[(23+i,23+j) for i in range(77) for j in range(i+1,77) if not hex_[i]&hex_[j]]
srg_check(100,E,22,0,6); print(line("HigmanSims",100,E))
