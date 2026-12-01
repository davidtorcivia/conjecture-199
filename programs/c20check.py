# Base B = C_20(2,3,7): triangle-free? non-bipartite? degree, kappa (brute force over small cuts), alpha, and tree profiles;
# then membership of B[t] via tree(B[t]) = max(#internal + t*#leaves) and kappa(B[t]) = t*kappa(B).
import itertools
n=20; S={2,3,7}; S|={n-s for s in S}
adj=[0]*n
for a in range(n):
    for b in range(n):
        if (b-a)%n in S: adj[a]|=1<<b
deg=bin(adj[0]).count("1")
tri=any(adj[a]>>b&1 and adj[b]&adj[a] for a in range(n) for b in range(n))
def conn(Sm):
    seen=Sm&-Sm; fr=seen
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nw=adj[v]&Sm&~seen; seen|=nw; fr|=nw
    return seen==Sm
full=(1<<n)-1
kap=deg
for r in range(1,deg):
    if any(not conn(full&~sum(1<<v for v in c)) for c in itertools.combinations(range(n),r)): kap=r; break
prof={}; alpha=0
for Sm in range(1,1<<n):
    sz=bin(Sm).count("1"); e=0; lv=0; T=Sm
    while T:
        v=(T&-T).bit_length()-1; T&=T-1; d=bin(adj[v]&Sm).count("1"); e+=d; lv+=(d==1)
    if e==0:
        if sz>alpha: alpha=sz
        continue
    if e//2!=sz-1 or not conn(Sm): continue
    prof[(lv,sz-lv)]=1
col=[-1]*n; col[0]=0; st=[0]; bip=True
while st:
    v=st.pop()
    for w in range(n):
        if adj[v]>>w&1:
            if col[w]<0: col[w]=1-col[v]; st.append(w)
            elif col[w]==col[v]: bip=False
print("C20(2,3,7): degree %d, triangle %s, bipartite %s, kappa %d, alpha %d" % (deg,tri,bip,kap,alpha))
print("max internal vertices by number of leaves:", {l:max(i for (ll,i) in prof if ll==l) for l in sorted({k[0] for k in prof})})
for t in (1,2,3,5):
    val=max((1+t if (l,i)==(2,0) else i+t*l) for (l,i) in prof)
    print("t=%d: tree(B[t]) = %d, kappa = %d, alpha = %d -> %s" % (t,val,kap*t,alpha*t,"in class" if val<=kap*t+2 else "not in class"))
