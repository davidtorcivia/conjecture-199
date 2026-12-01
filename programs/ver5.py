import itertools,sys
def analyse(n,E,label):
    adj=[0]*n
    for a,b in E: adj[a]|=1<<b; adj[b]|=1<<a
    full=(1<<n)-1
    def conn(mask):
        s=mask&-mask; seen=s; fr=s
        while fr:
            v=(fr&-fr).bit_length()-1; fr&=fr-1
            nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
        return seen==mask
    kappa=None
    for r in range(0,6):
        for S in itertools.combinations(range(n),r):
            m=0
            for v in S: m|=1<<v
            if not conn(full&~m): kappa=r; break
        if kappa is not None: break
    # tree / alpha by DFS over connected induced acyclic sets is heavy; brute force with edge-count DP
    tree=0; alpha=0
    ec=bytearray(1<<n) if n<=24 else None
    for m in range(1,1<<n):
        lb=m&-m; v=lb.bit_length()-1; r=m^lb
        e=ec[r]+bin(adj[v]&r).count("1")
        ec[m]=e if e<255 else 255
        c=bin(m).count("1")
        if e==0 and c>alpha: alpha=c
        if e==c-1 and c>tree and conn(m): tree=c
    deg=[bin(a).count("1") for a in adj]
    a2=adj[:]; ch=True; added=0
    while ch:
        ch=False
        for u in range(n):
            for v in range(u+1,n):
                if not a2[u]>>v&1 and bin(a2[u]).count("1")+bin(a2[v]).count("1")>=n-1:
                    a2[u]|=1<<v; a2[v]|=1<<u; ch=True; added+=1
    # primality: minimal module containing each pair
    prime=True
    for a,b in itertools.combinations(range(n),2):
        M=(1<<a)|(1<<b); grow=True
        while grow:
            grow=False
            for v in range(n):
                if M>>v&1: continue
                t=adj[v]&M
                if t and t!=M: M|=1<<v; grow=True
        if M!=full: prime=False; break
    # hamiltonian path by randomized DFS w/ Warnsdorff
    import random
    sys.setrecursionlimit(10000)
    found=False
    for start in range(n):
        path=[start]; used=1<<start; cnt=[0]
        def dfs():
            if len(path)==n: return True
            cnt[0]+=1
            if cnt[0]>200000: return False
            v=path[-1]; cand=[w for w in range(n) if adj[v]>>w&1 and not used_box[0]>>w&1]
            cand.sort(key=lambda w: bin(adj[w]&~used_box[0]).count("1"))
            for w in cand:
                path.append(w); used_box[0]|=1<<w
                if dfs(): return True
                path.pop(); used_box[0]&=~(1<<w)
            return False
        used_box=[used]
        if dfs(): found=True; break
    print(label,"n=%d kappa=%s alpha=%d tree=%d closure edges added=%d prime=%s hampath found=%s"%(n,kappa,alpha,tree,added,prime,found),flush=True)
# Neon example 1: K7 - C7 edges as clique vertices
I=list(range(7)); edges=[(a,b) for a,b in itertools.combinations(range(7),2) if (b-a)%7 not in (1,6)]
E=[]; K=list(range(7,7+len(edges)))
for (u,(a,b)) in zip(K,edges): E+= [(u,a),(u,b)]
E+=list(itertools.combinations(K,2))
analyse(7+len(edges),E,"neon n=21:")
# Neon example 3
S=[0,1,2]; A=list(range(3,15)); B=[15,16,17]; ys=[18,19,20,21]; z=22
E=list(itertools.combinations(S,2))+list(itertools.combinations(A,2))+list(itertools.combinations(B,2))
E+=[(s,x) for s in S for x in A+B]
for i,y in enumerate(ys): E+=[(y,A[3*i+j]) for j in range(3)]
E+=[(z,b) for b in B]
analyse(23,E,"neon n=23:")
