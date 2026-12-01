from lib import *
import sys
gs=["N????A?~FeXwNg]WH{?","N????A?~FeH{JwFw^_?","N????B?NHx^W}o|o]w?","N??????o@{fM|wzwZ{?"]
for g in gs:
    adj=g6_decode(g); print(g,"kappa",kappa(adj),"alpha",alpha(adj),"tree",tree_number(adj))
    I=max_indep_sets(adj)[0]
    print(" I=",sorted(bits(I)), "degs",[popc(adj[v]) for v in bits(I)])
    for v in range(len(adj)):
        if not (I>>v)&1: print("  O",v,"N_I",sorted(bits(adj[v]&I)),"N_O",sorted(bits(adj[v]&~I)))
