import itertools
# vertices: S=0..3, K=4,5, u=6, D=7..13
S=[0,1,2,3]; K=[4,5]; u=6; D=list(range(7,14)); n=14
adj=[0]*n
def add(a,b):
    adj[a]|=1<<b; adj[b]|=1<<a
for a,b in itertools.combinations(S+K,2): add(a,b)
for s in S: add(u,s)
for k in K:
    for d in D: add(k,d)
ND={0:[1,2,3,4],1:[1,2,5,6],2:[3,4,5,7],3:[1,2,6,7]}
for s,l in ND.items():
    for i in l: add(s,6+i)
full=(1<<n)-1
def conn(mask):
    if mask==0: return False
    start=mask&-mask; seen=start; fr=start
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
    return seen==mask
pc=[bin(i).count("1") for i in range(1<<n)]
# kappa
kappa=n-1
for m in range(1<<n):
    if pc[m]<kappa and not conn(full&~m): kappa=pc[m]
print("kappa",kappa)
# Hamiltonian path DP
dp=[0]*(1<<n)
for m in range(1,1<<n):
    if m&(m-1)==0: dp[m]=m; continue
    e=0; mm=m
    while mm:
        v=(mm&-mm).bit_length()-1; mm&=mm-1
        if dp[m^(1<<v)]&adj[v]: e|=1<<v
    dp[m]=e
print("traceable",dp[full]!=0)
istree=[False]*(1<<n); tree=0
for m in range(1,1<<n):
    c=pc[m]; e=0; mm=m
    while mm:
        v=(mm&-mm).bit_length()-1; mm&=mm-1
        e+=pc[adj[v]&m]
    if e==2*(c-1) and conn(m):
        istree[m]=True; tree=max(tree,c)
print("tree(G)",tree,"kappa+2 =",kappa+2)
cuts=[m for m in range(1<<n) if pc[m]==kappa and not conn(full&~m)]
print("number of minimum cuts",len(cuts))
worst=None
for Sm in cuts:
    best=0; per=[]
    for x in range(n):
        if Sm>>x&1:
            allowed=full&~Sm; bx=0; sub=allowed
            while True:
                W=sub|(1<<x)
                if istree[W] and pc[W]>bx: bx=pc[W]
                if sub==0: break
                sub=(sub-1)&allowed
            per.append((x,bx)); best=max(best,bx)
    print(" cut",[i for i in range(n) if Sm>>i&1],"T_S(x):",per,"max",best,"OK" if best>=kappa+3 else "VIOLATES (A)")
