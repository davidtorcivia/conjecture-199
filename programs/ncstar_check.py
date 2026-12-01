# Control for the unified necessary condition NC*:  if G has a Hamiltonian path then for all disjoint S, T
#     delta*(S,T) := 2|S| - 2|T| + sum_{t in T} d_{G-S}(t) - q(S,T) - 2 c0(S,T)  >=  -2,
# q = number of components C of G-S-T with e(C,T) odd, c0 = number with e(C,T) = 0.   (T empty: c(G-S) <= |S|+1.)
import random
src=open('tutte_check.py').read().split("random.seed(1)")[0]
exec(src)
def traceable(adj,n):
    full=(1<<n)-1; reach=[0]*(1<<n)
    for v in range(n): reach[1<<v]|=1<<v
    for S in range(1,1<<n):
        r=reach[S]
        while r:
            v=(r&-r).bit_length()-1; r&=r-1
            nb=adj[v]&~S
            while nb:
                w=(nb&-nb).bit_length()-1; nb&=nb-1
                reach[S|1<<w]|=1<<w
    return reach[full]!=0
def dstar_min(adj,n):
    best=None
    for S,T in all_pairs(n):
        if S|T==(1<<n)-1 and T==0: continue
        d,info=delta(adj,n,S,T)
        if (S|T)==(1<<n)-1: c0=0
        else: c0=sum(1 for C,k in info if k==0)
        v=d-2*c0
        if best is None or v<best: best=v
    return best
random.seed(4); tr=0; ntr=0; ntr_ok=0
for trial in range(1500):
    n=random.randint(4,8); p=random.choice([0.25,0.35,0.45,0.6])
    adj=[0]*n
    for a in range(n):
        for b in range(a+1,n):
            if random.random()<p: adj[a]|=1<<b; adj[b]|=1<<a
    if len(comps(adj,(1<<n)-1))!=1: continue
    t=traceable(adj,n); m=dstar_min(adj,n)
    if t:
        tr+=1; assert m>=-2, ("NC* fails on a traceable graph",n,adj,m)
    else:
        ntr+=1; ntr_ok+=(m>=-2)
print("traceable graphs:",tr,"(NC* holds on all); non-traceable connected graphs:",ntr,"of which NC* fails to detect:",ntr_ok)
