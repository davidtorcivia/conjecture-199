from lib import *
import itertools, random
n=25; S=[2,3,7,8,17,18,22,23]
adj=from_edges(n,[(i,(i+s)%n) for i in range(n) for s in S]); full=(1<<n)-1
# structure: residues mod 5
ok=all(((j-i)%5 in (2,3)) for i,j in edges(adj)); print("every edge joins residues differing by +-2 mod 5:",ok)
B=from_edges(n,[(i,j) for i in range(n) for j in range(i+1,n) if (j-i)%5 in (2,3)])
missing=[(i,j) for i,j in edges(B) if not adj[i]>>j&1]
print("C5[5] has",len(edges(B)),"edges; removed",len(missing),"edges; all removed differences:",sorted(set((j-i)%n for i,j in missing)))
# diameter
def dist_from(s):
    d={s:0}; q=[s]
    for x in q:
        for y in bits(adj[x]):
            if y not in d: d[y]=d[x]+1; q.append(y)
    return d
print("diameter:",max(max(dist_from(s).values()) for s in range(n)))
# girth 4 and 5-cycle
c4=[(a,b,c,d) for a in range(n) for b in bits(adj[a]) for c in bits(adj[b]) if c!=a for d in bits(adj[c]&adj[a]) if d!=b]
print("a 4-cycle:",c4[0])
c5=None
for a in range(n):
    for b in bits(adj[a]):
        for c in bits(adj[b]):
            if c==a: continue
            for d in bits(adj[c]):
                if d in (a,b): continue
                for e in bits(adj[d]&adj[a]):
                    if e not in (b,c): c5=(a,b,c,d,e); break
                if c5: break
            if c5: break
        if c5: break
    if c5: break
print("a 5-cycle:",c5, "induced:", all((adj[c5[i]]>>c5[j]&1)==((j-i)%5 in (1,4)) for i in range(5) for j in range(5) if i!=j))
# complement connected
comp=[full&~adj[v]&~(1<<v) for v in range(n)]
print("complement connected:",is_conn_mask(comp,full))
# Hamiltonian cycle 0,2,4,...
hc=[(2*i)%n for i in range(n)]
print("Hamiltonian cycle x->x+2:",len(set(hc))==n and all(adj[hc[i]]>>hc[(i+1)%n]&1 for i in range(n)))
# maximum independent sets
M=max_indep_sets(adj); print("number of maximum independent sets:",len(M))
print(" each is a union of two residue classes:",all(len(set(v%5 for v in bits(I)))==2 for I in M))
# codegrees
cod=sorted(set(popc(adj[a]&adj[b]) for a in range(n) for b in range(a+1,n) if not adj[a]>>b&1)); print("codegrees of nonadjacent pairs:",cod)
# trees of size 10: shapes
def all_trees(adj,size):
    res=set()
    def rec(T,once,twice,excl,sz):
        if sz==size: res.add(T); return
        cand=once&~twice&~T&~excl; ex=excl
        for v in bits(cand):
            a=adj[v]; rec(T|(1<<v),once|a,twice|(once&a),ex,sz+1); ex|=1<<v
    ex0=0
    for r in range(n):
        rec(1<<r,adj[r],0,ex0,1); ex0|=1<<r
    return res
T10=all_trees(adj,10); print("number of induced trees on 10 vertices:",len(T10))
import collections
shapes=collections.Counter(tuple(sorted(popc(adj[v]&T) for v in bits(T))) for T in T10); print("degree sequences of the 10-vertex induced trees:",dict(shapes))
