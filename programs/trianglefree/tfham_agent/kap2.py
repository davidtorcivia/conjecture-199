# kap2.py < lines: kappa by the previous agent's python max-flow (all non-adjacent pairs), degrees, triangle-free, bipartite
import sys
sys.path.insert(0,'prev')
import lib
from conv import parse
for l in sys.stdin:
    if not l.strip(): continue
    lab,n,E=parse(l); adj=lib.from_edges(n,E)
    print(lab,"n=%d degs=%s trifree=%s bip=%s kappa(lib.py)=%d"%(n,sorted(set(lib.popc(a) for a in adj)),lib.triangle_free(adj),lib.is_bipartite(adj),lib.kappa(adj)),flush=True)
