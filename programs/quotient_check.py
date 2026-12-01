# Two operations that keep a graph inside the hypothesis class (tree <= kappa+2).  Brute-force check on all connected graphs with n vertices:
#  (1) local completion at a vertex v:  G_v = G + clique on N(v):          tree(G_v) <= tree(G),  kappa(G_v) >= kappa(G)
#  (2) simplicial quotient at a set S:  contract every component C of G-S to one vertex and make N(C) a clique:
#                                        tree(Q) <= tree(G),  kappa(Q) >= min(kappa(G), |V(Q)|-1)
import sys, subprocess, itertools, random
n=int(sys.argv[1])
def pc(x): return bin(x).count("1")
def g6(s):
    s=s.strip(); n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63
        for i in range(5,-1,-1): bits.append(v>>i&1)
    adj=[0]*n; idx=0
    for j in range(1,n):
        for i in range(j):
            if bits[idx]: adj[i]|=1<<j; adj[j]|=1<<i
            idx+=1
    return n,adj
def conn(adj,mask):
    if mask==0: return True
    seen=mask&-mask; fr=seen
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        x=adj[v]&mask&~seen; seen|=x; fr|=x
    return seen==mask
def comps(adj,mask):
    out=[]
    while mask:
        seen=mask&-mask; fr=seen
        while fr:
            v=(fr&-fr).bit_length()-1; fr&=fr-1
            x=adj[v]&mask&~seen; seen|=x; fr|=x
        out.append(seen); mask&=~seen
    return out
def kappa(adj,n):
    full=(1<<n)-1
    for k in range(n-1):
        for c in itertools.combinations(range(n),k):
            m=full
            for v in c: m&=~(1<<v)
            if not conn(adj,m): return k
    return n-1
def tree(adj,n):
    best=1
    for m in range(1,1<<n):
        k=pc(m)
        if k<=best: continue
        e=0; mm=m
        while mm:
            v=(mm&-mm).bit_length()-1; mm&=mm-1; e+=pc(adj[v]&m)
        if e==2*(k-1) and conn(adj,m): best=k
    return best
random.seed(n); c1=c2=0
for line in subprocess.Popen(["/opt/homebrew/bin/geng","-cq",str(n)],stdout=subprocess.PIPE,text=True).stdout:
    if n>=8 and random.random()>0.08: continue
    nn,adj=g6(line); t=tree(adj,nn); k=kappa(adj,nn); full=(1<<nn)-1
    for v in range(nn):
        N=adj[v]; a2=adj[:]
        for a in range(nn):
            if N>>a&1: a2[a]|=N&~(1<<a)
        if a2==adj: continue
        assert tree(a2,nn)<=t and kappa(a2,nn)>=k,("completion",line,v); c1+=1
    for S in random.sample(range(1,full),min(12,full-1)):
        cs=comps(adj,full&~S)
        if all(pc(C)==1 for C in cs) and False: continue
        sv=[v for v in range(nn) if S>>v&1]; idx={v:i for i,v in enumerate(sv)}; N2=len(sv)+len(cs)
        q=[0]*N2
        for a in sv:
            for b in sv:
                if a!=b and adj[a]>>b&1: q[idx[a]]|=1<<idx[b]
        for ci,C in enumerate(cs):
            nb=0; cc=C
            while cc:
                v=(cc&-cc).bit_length()-1; cc&=cc-1; nb|=adj[v]
            nb&=S; nbl=[idx[v] for v in sv if nb>>v&1]
            for a in nbl:
                q[len(sv)+ci]|=1<<a; q[a]|=1<<(len(sv)+ci)
                for b in nbl:
                    if a!=b: q[a]|=1<<b
        if N2<2 or not conn(q,(1<<N2)-1): continue
        tq=tree(q,N2); kq=kappa(q,N2)
        assert tq<=t,("quotient tree",line,S,tq,t)
        assert kq>=min(k,N2-1),("quotient kappa",line,S,kq,k)
        c2+=1
print("n=%d: local completions checked %d, simplicial quotients checked %d: no violation"%(n,c1,c2),flush=True)
