# Real example with non-touchers at kappa = 6 (parameters (r,q,p,Delta) = (9,0,1,2) suggested by the single-low LP):
# components 0..10; low z = {0,1,2,3}; two non-touchers v1 = v2 = {4..10}; seven touchers = (3 of {0..3}) + (complement of a Fano line in {4..10}).
import itertools
exec(open('wcheck.py').read().split("def gen(kap):")[0])
fano=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
miss=[0,0,1,1,2,2,3]                                   # element of {0..3} missed by each toucher
touch=[frozenset(set(range(4))-{miss[i]})|frozenset(4+x for x in range(7) if x not in fano[i]) for i in range(7)]
S=touch+[frozenset(range(4,11)),frozenset(range(4,11)),frozenset(range(4))]
kap=6; s=len(S); n=s+11; adj=[0]*n; z=s-1
for a in range(s):
    for b in range(s):
        if a!=b and not ({a,b}&{z} and {a,b}&{7,8}): adj[a]|=1<<b       # no edge between z and the two non-touchers
for v,R in enumerate(S):
    for i in R: adj[v]|=1<<(s+i); adj[s+i]|=1<<v
print("n =",n,"min degree",min(bin(a).count("1") for a in adj),flush=True)
t=tree_num(adj,n,kap+2); print("tree =",t if t<=kap+2 else ">%d"%(kap+2),flush=True)
k=kappa(adj,n); print("kappa =",k,flush=True)
if t<=kap+2 and k==kap:
    stats={'graphs':0,'cutsets':0,'with_low':0,'maxs_minus_2k':-99,'shapes':set()}
    print("check:",check(adj,n,kap,stats),flush=True); sh=stats.pop('shapes'); print(stats, sorted(x[:6] for x in sh))
