# Independent check of the blow-up claim for the Clebsch graph: tree(B[t]) = max over induced trees T of B of (#internal + t*#leaves)
# (single vertex: 1; single edge: 1 + t), kappa(B[t]) = t*kappa(B), alpha(B[t]) = t*alpha(B).  Brute force over all 2^16 subsets of B.
n=16; adj=[0]*n
for a in range(n):
    for b in range(n):
        if bin(a^b).count("1") in (1,4): adj[a]|=1<<b
def conn(S):
    seen=S&-S; fr=seen
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nw=adj[v]&S&~seen; seen|=nw; fr|=nw
    return seen==S
prof={}
for S in range(1,1<<n):
    sz=bin(S).count("1"); e=0; leaves=0; T=S
    while T:
        v=(T&-T).bit_length()-1; T&=T-1; d=bin(adj[v]&S).count("1"); e+=d; leaves+=(d==1)
    if e//2!=sz-1 or not conn(S): continue
    key=(leaves, sz-leaves); prof[key]=prof.get(key,0)+1
print("profiles (leaves, internal) of induced trees of the Clebsch graph with >= 4 leaves:", sorted(k for k in prof if k[0]>=4))
for t in (1,2,3,4,6):
    val=max((1 if (l,i)==(0,1) else (1+t if (l,i)==(2,0) else i+t*l)) for (l,i) in prof)
    print("t=%d: tree(Clebsch[t]) = %d, kappa = %d  -> %s" % (t,val,5*t,"in class" if val<=5*t+2 else "not in class"))
