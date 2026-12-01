# Real-graph control WITH low vertices: split-type graphs (S a clique, singleton components) at kappa = 6, 7.
# For a split graph with clique S and independent side C:  tree = max(1 + max row weight, 2 + max symmetric difference of rows),
# kappa >= min column degree (checked directly below by brute force on a sample).  Then the full check() of wcheck.py.
import random, sys, time, itertools
exec(open('wcheck.py').read().split("def gen(kap):")[0])
def build(kap,degs,c,rows):
    s=len(degs); n=s+c; adj=[0]*n
    for a in range(s):
        for b in range(s):
            if a!=b: adj[a]|=1<<b
    for v,R in enumerate(rows):
        for i in R: adj[v]|=1<<(s+i); adj[s+i]|=1<<v
    return n,adj
random.seed(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time()
profiles=[(6,7,0,[5]),(6,7,1,[5]),(6,8,0,[5]),(6,9,0,[5]),(6,9,0,[4]),(7,8,0,[6]),(7,8,1,[6]),(7,9,0,[6]),(7,9,0,[5])]
stats={'graphs':0,'cutsets':0,'with_low':0,'maxs_minus_2k':-99,'shapes':set()}; tried=0; hyp=0; kchk=0
# the hand example first
kap=6; miss=[(0,1),(1,2),(2,3),(3,4),(4,0),(5,6),(7,8)]
rows=[set(range(9))-set(m) for m in miss]+[set(range(5))]
n,adj=build(6,[7]*7+[5],9,rows)
assert tree_num(adj,n,8)<=8 and kappa(adj,n)==6
assert check(adj,n,6,stats); print("hand example (kappa=6, n=17): all assertions pass;",{k:v for k,v in stats.items() if k!='shapes'},flush=True)
while time.time()-t0<T:
    kap,r,q,lows=random.choice(profiles); degs=[kap+1]*r+[kap]*q+lows; s=len(degs); c=s+1; tried+=1
    rows=[set(random.sample(range(c),d)) for d in degs]
    if any(sum(1 for R in rows if i in R)<kap for i in range(c)): continue
    if max(len(a^b) for a,b in itertools.combinations(rows,2))>kap: continue
    n,adj=build(kap,degs,c,rows); hyp+=1
    if kchk<3:
        assert tree_num(adj,n,kap+2)<=kap+2 and kappa(adj,n)==kap; kchk+=1
    if check(adj,n,kap,stats): stats['graphs']+=1
sh=stats.pop('shapes')
print("tried",tried,"satisfying hypotheses",hyp,stats)
print("shapes with low vertices:",sorted(set(x[:6] for x in sh if x[4]>0)))
