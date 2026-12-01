# Machine check of the families in Neon note 40: G_cyclic(s,kappa) and K_3 with m vertices on each pair.
import itertools
def stats(n,adj):
    full=(1<<n)-1
    def comps(mask):
        c=0
        while mask:
            seen=mask&-mask; fr=seen
            while fr:
                v=(fr&-fr).bit_length()-1; fr&=fr-1; nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
            mask&=~seen; c+=1
        return c
    kap=n; cc={}
    for S in range(full):
        c=comps(full&~S); cc[S]=c
        if c>1: kap=min(kap,bin(S).count("1"))
    tr=1
    for S in range(1,full+1):
        sz=bin(S).count("1")
        if sz<=tr: continue
        ee=sum(bin(adj[v]&S).count("1") for v in range(n) if S>>v&1)
        if ee==2*(sz-1) and comps(S)==1: tr=sz
    return kap,tr,cc
def mk(n,edges):
    adj=[0]*n
    for a,b in edges: adj[a]|=1<<b; adj[b]|=1<<a
    return adj
def cyclic(s,kap):
    K=list(range(s)); core=list(range(s,s+kap+1)); cyc=list(range(s+kap+1,2*s+kap+1)); n=2*s+kap+1
    E=[(a,b) for a,b in itertools.combinations(K,2)]+[(c,u) for c in core for u in K]+[(cyc[i],K[(i+j)%s]) for i in range(s) for j in range(kap)]
    return n,mk(n,E)
for s,kap in ((4,2),(5,2),(6,2),(5,3)):
    n,adj=cyclic(s,kap); k_,tr,cc=stats(n,adj); m=-(-(tr-2)//k_)
    D=max(cc[S]-(m-1)*bin(S).count("1") for S in cc)
    print("G_cyclic(s=%d,kappa=%d): n=%d kappa=%d tree=%d m=%d  D=max_S c(G-S)-(m-1)|S| = %d  (claimed kappa=%d, tree=%d, D>=%d)"%(s,kap,n,k_,tr,m,D,kap,2*kap+2,kap+1))
for m_ in (2,3):
    # triangle a,b,c; m vertices adjacent to each pair
    n=3+3*m_; E=[(0,1),(0,2),(1,2)]; v=3
    for pair in ((0,1),(0,2),(1,2)):
        for _ in range(m_): E+=[(v,pair[0]),(v,pair[1])]; v+=1
    adj=mk(n,E); k_,tr,cc=stats(n,adj); mm=-(-(tr-2)//k_)
    D=max(cc[S]-(mm-1)*bin(S).count("1") for S in cc)
    print("K3 + %d per pair: n=%d kappa=%d tree=%d m=%d D=%d  (claimed kappa=2, tree=%d, D=3)"%(m_,n,k_,tr,mm,D,2*m_+2))
