from lib import *
from t5 import all_trees
import glob, collections, sys
seen=set(); tot=collections.Counter(); N=0
for f in sorted(glob.glob('near_a_*.txt')):
    for line in open(f):
        g=line.split()[-1]
        if g in seen: continue
        seen.add(g)
        adj=g6_decode(g); n=len(adj); d=min(popc(a) for a in adj)
        if alpha(adj)<d+2: continue
        trees=all_trees(adj,d+3)
        for I in max_indep_sets(adj):
            N+=1; types=set()
            for T in trees:
                TO=T&~I; TI=T&I
                # T1: exists b in TI with TO subset N(b)
                for b in bits(TI):
                    if TO&~adj[b]==0: types.add('T1:Icentre-Ispider')
                # T2: exists u in TO: every other O vertex of T adjacent to u
                for u in bits(TO):
                    if (TO&~(1<<u))&~adj[u]==0:
                        types.add('T2:Ocentre-star+Ipend')
                        if popc(TO)>=2: types.add('T2b:Ocentre-with-Oleaf')
                if is_conn_mask(adj,TO): types.add('T3:O-part-connected')
                if popc(TO)==2 and is_conn_mask(adj,TO): types.add('T4:O-edge-doublestar-I')
            for t in types: tot[t]+=1
            if 'T1:Icentre-Ispider' not in types or 'T3:O-part-connected' not in types:
                print(g,"I",sorted(bits(I)),"types",sorted(types))
print(N,dict(tot))
