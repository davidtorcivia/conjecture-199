# tree number, kappa, alpha for some named triangle-free non-bipartite graphs (bitmask brute force)
import itertools, sys
def stats(n, edges):
    adj=[0]*n
    for a,b in edges: adj[a]|=1<<b; adj[b]|=1<<a
    full=(1<<n)-1
    def conn(S):
        if not S: return True
        seen=S&-S; fr=seen
        while fr:
            v=(fr&-fr).bit_length()-1; fr&=fr-1
            nw=adj[v]&S&~seen; seen|=nw; fr|=nw
        return seen==S
    tree=alpha=0
    for S in range(1,full+1):
        sz=bin(S).count("1")
        if sz<=tree and sz<=alpha: continue
        e=0; T=S
        while T:
            v=(T&-T).bit_length()-1; T&=T-1; e+=bin(adj[v]&S).count("1")
        e//=2
        if e==0 and sz>alpha: alpha=sz
        if e==sz-1 and sz>tree and conn(S): tree=sz
    dmin=min(bin(a).count("1") for a in adj); kap=dmin
    for r in range(1,dmin):
        for c in itertools.combinations(range(n),r):
            S=full
            for v in c: S&=~(1<<v)
            if not conn(S): kap=min(kap,r); break
        if kap<dmin: break
    return kap,alpha,tree
def andrasfai(k):
    n=3*k-1; return n,[(i,(i+d)%n) for i in range(n) for d in range(1,n,3) ]
def clebsch():
    return 16,[(a,b) for a in range(16) for b in range(a) if bin(a^b).count("1") in (1,4)]
def blowup(n,edges,t):
    return n*t,[(a*t+i,b*t+j) for a,b in edges for i in range(t) for j in range(t)]
G={"Andrasfai(3) = Wagner":andrasfai(3),"Andrasfai(4)":andrasfai(4),"Andrasfai(5)":andrasfai(5),"Andrasfai(6)":andrasfai(6),"Clebsch (folded 5-cube)":clebsch(),
   "C5[2]":blowup(5,[(i,(i+1)%5) for i in range(5)],2),"C5[3]":blowup(5,[(i,(i+1)%5) for i in range(5)],3),"Wagner[2]":blowup(*andrasfai(3),2)}
for name,(n,e) in G.items():
    e=list({(min(a,b),max(a,b)) for a,b in e})
    kap,al,tr=stats(n,e); print("%-26s n=%2d kappa=%d alpha=%d tree=%d  %s" % (name,n,kap,al,tr,"in class" if tr<=kap+2 else "NOT in class"), flush=True)
