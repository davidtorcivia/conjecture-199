from lib import *
for s in open('gap13_d3.txt'):
    g=s.split()[-1]; adj=g6_decode(g); print(s.strip()); 
    for I in max_indep_sets(adj)[:1]:
        Il=sorted(bits(I)); print(" I=",Il)
        for v in range(len(adj)):
            if not (I>>v)&1: print("  O",v,"N_I",sorted(bits(adj[v]&I)),"N_O",sorted(bits(adj[v]&~I)))
