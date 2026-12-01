# Targeted control: real graphs whose minimum critical cutset contains LOW vertices (meeting <= kappa-1 components).
# Singleton components; prescribed numbers of saturated / degree-kappa / low rows; random S-S edges.  Then full check() from wcheck.py.
import random, sys, time, itertools
src=open('wcheck.py').read().split("def gen(kap):")[0]
exec(src)
def gen2(kap,r,q,lows):
    s=r+q+len(lows); c=s+1; n=s+c
    degs=[kap+1]*r+[kap]*q+list(lows)
    for attempt in range(200):
        rows=[set(random.sample(range(c),d)) for d in degs]
        if all(sum(1 for R in rows if i in R)>=kap for i in range(c)): break
    else: return None
    adj=[0]*n
    for v,R in enumerate(rows):
        for i in R: adj[v]|=1<<(s+i); adj[s+i]|=1<<v
    pe=random.choice([0.5,0.7,0.85,1.0])
    for a in range(s):
        for b in range(a+1,s):
            if random.random()<pe: adj[a]|=1<<b; adj[b]|=1<<a
    return n,adj
random.seed(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time()
profiles=[(4,5,0,[3]),(4,6,0,[3,3]),(4,5,1,[3]),(5,6,0,[4]),(5,6,0,[3]),(5,7,0,[4,4]),(5,6,1,[4])]
stats={'graphs':0,'cutsets':0,'with_low':0,'maxs_minus_2k':-99,'shapes':set()}; tried=0; hyp=0
while time.time()-t0<T:
    kap,r,q,lows=random.choice(profiles); g=gen2(kap,r,q,lows); tried+=1
    if g is None: continue
    n,adj=g
    if min(bin(a).count("1") for a in adj)<kap: continue
    if tree_num(adj,n,kap+2)>kap+2: continue
    if kappa(adj,n)<kap: continue
    hyp+=1
    if check(adj,n,kappa(adj,n),stats): stats['graphs']+=1
sh=stats.pop('shapes')
print("tried",tried,"satisfying hypotheses",hyp,stats)
print("shapes with low vertices:",[x for x in sorted(sh) if x[4]>0][:10])
