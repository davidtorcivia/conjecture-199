# fam.py: verify circulant counterexamples: kappa (max-flow), alpha, regularity, triangle-free, non-bipartite; write edge lists
from lib import *
import sys
cases=[(25,[2,3,7,8]),(30,[2,3,7,8,12]),(30,[1,4,6,9,11]),(35,[2,3,7,8,12,13]),(40,[2,3,7,8,12,13]),(40,[3,4,5,11,12,13,20]),(40,[2,3,7,8,12,13,17]),(44,[2,5,6,9,13,16,17])]
for n,H in cases:
    S=sorted(set(H)|set(n-h for h in H))
    adj=from_edges(n,[(i,(i+s)%n) for i in range(n) for s in S])
    k=popc(adj[0]); al=alpha(adj)
    name="circ_%d_%s"%(n,"_".join(map(str,H)))
    with open(name+".edges","w") as f:
        f.write("%d\n"%n)
        for a,b in edges(adj): f.write("%d %d\n"%(a,b))
    print(name,"n",n,"k",k,"trianglefree",triangle_free(adj),"bip",is_bipartite(adj),"kappa",kappa(adj),"alpha",al,"alpha-kappa",al-kappa(adj),flush=True)
