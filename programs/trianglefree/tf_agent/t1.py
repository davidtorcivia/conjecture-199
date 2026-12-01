from lib import *
for s in ["J????A?~Bf?","J???CBw]R{?","K????A?~FeH{"]:
    adj=g6_decode(s); print(s,"alpha",alpha(adj),"tree",tree_number(adj),"bip",is_bipartite(adj)); show(adj)
