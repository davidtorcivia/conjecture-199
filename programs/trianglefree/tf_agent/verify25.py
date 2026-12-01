# Independent verification of the candidate counterexample C_25(±2,±3,±7,±8)
from lib import *
import itertools, time
n=25; S=[2,3,7,8,17,18,22,23]
assert sorted(S)==sorted((-s)%n for s in S)
adj=from_edges(n,[(i,(i+s)%n) for i in range(n) for s in S])
print("n",n,"degrees",sorted(set(popc(a) for a in adj)),"edges",len(edges(adj)))
print("triangle-free:",triangle_free(adj))
print("bipartite:",is_bipartite(adj))
print("connected:",is_conn_mask(adj,(1<<n)-1))
print("kappa (max-flow, all nonadjacent pairs):",kappa(adj))
a=alpha(adj); print("alpha (branch&bound):",a)
# brute-force alpha check: is there an independent set of size 11? enumerate by simple recursion without bounding tricks
def indep_exists(size):
    def rec(cand,need):
        if need==0: return True
        if popc(cand)<need: return False
        v=(cand&-cand).bit_length()-1
        return rec(cand&~((1<<v)|adj[v]),need-1) or rec(cand&~(1<<v),need)
    return rec((1<<n)-1,size)
print("independent set of size 10 exists:",indep_exists(10)," of size 11 exists:",indep_exists(11))
I=[v for v in range(n) if v%5 in (0,1)]
print("explicit independent set (residues 0,1 mod 5):",I, all(not (adj[x]>>y)&1 for x in I for y in I))
t0=time.time(); t=tree_number(adj); print("tree number (growth enumeration, all roots): ",t,"time %.1fs"%(time.time()-t0))
