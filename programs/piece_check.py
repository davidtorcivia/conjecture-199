# Piece Lemma: G connected, k >= 1, tree(G) <= k+2.  For every S and every family of pairwise anticomplete connected
# sets in G-S, each with >= k neighbours in S, the family has at most |S|+1 members.
# Exhaustive test over all connected graphs on n vertices (geng), with k = tree(G)-2 (the strongest case).
# Sharpness probe: the same with k = tree(G)-3 (hypothesis violated by one) should produce failures.
import sys, subprocess
n=int(sys.argv[1]); resmod=sys.argv[2] if len(sys.argv)>2 else None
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
def analyse(n,adj):
    full=(1<<n)-1
    nb=[0]*(1<<n); con=[False]*(1<<n); ne=[0]*(1<<n)
    for m in range(1,1<<n):
        low=m&-m; v=low.bit_length()-1; r=m^low
        nb[m]=nb[r]|adj[v]; ne[m]=ne[r]+pc(adj[v]&r)
        if r==0: con[m]=True
    # connectivity by increasing mask: m connected iff exists v in m with m-v connected and v adjacent to m-v, or |m|=1
    for m in range(1,1<<n):
        if m&(m-1)==0: continue
        seen=m&-m; fr=seen
        while fr:
            v=(fr&-fr).bit_length()-1; fr&=fr-1
            x=adj[v]&m&~seen; seen|=x; fr|=x
        con[m]=(seen==m)
    t=max(pc(m) for m in range(1,1<<n) if con[m] and ne[m]==pc(m)-1)
    res={}
    for k in (t-2,t-3):
        if k<1: res[k]=None; continue
        worst=-99; wit=None
        for S in range(1<<n):
            R=full&~S; s=pc(S)
            if pc(R)<s+2: continue
            cand=[]; P=R
            while P:
                if con[P] and pc(nb[P]&S)>=k: cand.append(P)
                P=(P-1)&R
            if len(cand)<s+2: continue
            mins=[P for P in cand if not any(Q!=P and Q&P==Q for Q in cand)]
            if len(mins)<s+2: continue
            # maximum family of pairwise disjoint, anticomplete sets
            mins.sort(key=pc)
            best=0
            def go(i,used,cnt):
                nonlocal best
                if cnt>best: best=cnt
                if best>=s+2 or cnt+len(mins)-i<=best: return
                for j in range(i,len(mins)):
                    P=mins[j]
                    if P&used: continue
                    go(j+1,used|P|nb[P],cnt+1)
                    if best>=s+2: return
            go(0,0,0)
            if best-s>worst: worst=best-s; wit=S
        res[k]=(worst,wit)
    return t,res
cmd=["/opt/homebrew/bin/geng","-cq",str(n)]+([resmod] if resmod else [])
tot=0; fail=0; sharp=0; tight=0; ex=None
for line in subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line); t,res=analyse(nn,adj)
    if res[t-2] is None: continue
    tot+=1
    w,_=res[t-2]
    if w>=2: fail+=1; print("FAIL",line.strip(),t,res[t-2],flush=True)
    if w==1: tight+=1
    if res.get(t-3) and res[t-3][0]>=2:
        sharp+=1
        if ex is None: ex=(line.strip(),t,res[t-3])
print("n=%d %s: graphs %d; Piece Lemma failures (k = tree-2): %d; tight (N = |S|+1): %d; with k = tree-3 the bound is exceeded in %d graphs, e.g. %s"%(n,resmod or "",tot,fail,tight,sharp,ex),flush=True)
