# Explicit member of the split-graph "collapse" family at kappa = 8, (k, m) = (20, 15):
# I = the 15 edges of K_6; K = the 20 triples T of {0..5}; T ~ e  iff  e lies inside T or inside the complement of T.  K is a clique.
import itertools, random
pts=list(itertools.combinations(range(6),2)); trip=list(itertools.combinations(range(6),3))
row={T:frozenset(e for e in pts if set(e)<=set(T) or not set(e)&set(T)) for T in trip}
adj={}
def add(a,b): adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
for a,b in itertools.combinations(trip,2): add(('K',a),('K',b))
for T in trip:
    for e in row[T]: add(('K',T),('I',e))
degI=sorted(set(len(adj[('I',e)]) for e in pts))
print("n =",len(adj),"; row sizes",sorted(set(len(r) for r in row.values())),"; I-degrees",degI)
# split graph, K a clique of 20 > min I-degree, some I-vertex not complete to K  =>  kappa = min I-degree
print("kappa =",degI[0])
star=max(len(r) for r in row.values())+1
dstar=max(2+len(row[a]^row[b]) for a,b in itertools.combinations(trip,2))
print("largest induced tree =",max(star,dstar),"(star",star,", double star",dstar,");  kappa + 2 =",degI[0]+2)
print("pairwise row intersections:",sorted(set(len(row[a]&row[b]) for a,b in itertools.combinations(trip,2))))
def ham():
    nodes=list(adj)
    for attempt in range(200000):
        v=random.choice(nodes); path=[v]; used={v}
        while True:
            nb=[w for w in adj[path[-1]] if w not in used]
            if not nb: break
            w=min(nb,key=lambda w:(sum(1 for z in adj[w] if z not in used),random.random()))
            path.append(w); used.add(w)
        if len(path)==len(nodes): return path,attempt
    return None,attempt
random.seed(0); p,att=ham()
print("Hamiltonian path found:",p is not None,"after",att+1,"attempts")
if p:
    assert all(p[i+1] in adj[p[i]] for i in range(len(p)-1)) and len(set(p))==35
    print(" ".join(("".join(map(str,x[1]))) for x in p))
