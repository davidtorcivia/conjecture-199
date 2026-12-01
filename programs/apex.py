# For every connected graph C with alpha(C)<=2 (complement triangle-free) on n vertices:
#  (a) Lemma H-Apex: for all x != y, C + universal apex has a Hamiltonian path from x to y
#  (b) H-Link(3), case B empty: a non-adjacent pair cannot consist of two vertices that are never Hamiltonian-path endpoints of C
import sys, itertools
def dec(g):
    n=ord(g[0])-63; adj=[0]*n; k=0
    for j in range(1,n):
        for i in range(j):
            if (ord(g[1+k//6])-63)>>(5-k%6)&1: adj[i]|=1<<j; adj[j]|=1<<i
            k+=1
    return n,adj
def hp(n,adj):
    full=(1<<n)-1; res=set()
    for x in range(n):
        reach=[0]*(1<<n); reach[1<<x]=1<<x
        for m in range(1<<n):
            e=reach[m]
            while e:
                vb=e&-e; e^=vb; v=vb.bit_length()-1
                nb=adj[v]&~m
                while nb:
                    wb=nb&-nb; nb^=wb; reach[m|wb]|=wb
        e=reach[full]
        while e:
            vb=e&-e; e^=vb; res.add((x,vb.bit_length()-1))
    return res
cnt=0; fa=0; fb=0
for line in sys.stdin:
    g=line.strip(); n,cadj=dec(g); full=(1<<n)-1
    adj=[(full&~cadj[v])&~(1<<v) for v in range(n)]
    # connected?
    seen=1; fr=1
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1; nb=adj[v]&~seen; seen|=nb; fr|=nb
    if seen!=full: continue
    cnt+=1
    a2=[adj[v]|(1<<n) for v in range(n)]+[full]
    P=hp(n+1,a2)
    for x,y in itertools.combinations(range(n),2):
        if (x,y) not in P: fa+=1; print("H-Apex FAIL",g,x,y); break
    if n>=2:
        Q=hp(n,adj); ends={x for x,_ in Q}
        non=[v for v in range(n) if v not in ends]
        if any(not adj[a]>>b&1 for a,b in itertools.combinations(non,2)): fb+=1; print("B-empty FAIL",g,non)
print("n=%d connected alpha<=2 graphs: %d; H-Apex failures: %d; B-empty failures: %d"%(n,cnt,fa,fb))
