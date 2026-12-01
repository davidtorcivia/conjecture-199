# Data for the merging step: 2-connected graphs that are NOT traceable but DO have a spanning path-plus-cycles cover
# (so every failure is a pure "cannot merge" failure), with tree(G) - kappa(G) as small as possible.
import sys, subprocess, itertools
n=int(sys.argv[1]); resmod=sys.argv[2] if len(sys.argv)>2 else None; maxgap=int(sys.argv[3]) if len(sys.argv)>3 else 3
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
def traceable(adj,n):
    full=(1<<n)-1; reach=[0]*(1<<n)
    for v in range(n): reach[1<<v]=1<<v
    for S in range(1,full):
        r=reach[S]
        if not r: continue
        nbs=0
        while r:
            v=(r&-r).bit_length()-1; r&=r-1; nbs|=adj[v]
        nbs&=~S
        while nbs:
            w=(nbs&-nbs).bit_length()-1; nbs&=nbs-1
            reach[S|1<<w]|=1<<w
    return reach[full]!=0
def conn(adj,mask):
    seen=mask&-mask; fr=seen
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        x=adj[v]&mask&~seen; seen|=x; fr|=x
    return seen==mask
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
def cover(adj,n):
    # 2-factor of G+z by backtracking on edges; returns list of cycles (as vertex lists) with z = n
    N=n+1; ad=[a|(1<<n) for a in adj]+[(1<<n)-1]
    edges=[(a,b) for a in range(N) for b in range(a+1,N) if ad[a]>>b&1]
    deg=[0]*N; chosen=[]
    def go(i):
        if all(d==2 for d in deg): return True
        if i==len(edges): return False
        for v in range(N):
            need=2-deg[v]
            if need>0 and sum(1 for (a,b) in edges[i:] if (a==v or b==v) and deg[a]<2 and deg[b]<2)<need: return False
        a,b=edges[i]
        if deg[a]<2 and deg[b]<2:
            deg[a]+=1; deg[b]+=1; chosen.append((a,b))
            if go(i+1): return True
            deg[a]-=1; deg[b]-=1; chosen.pop()
        return go(i+1)
    if not go(0): return None
    nb={v:[] for v in range(N)}
    for a,b in chosen: nb[a].append(b); nb[b].append(a)
    seen=set(); cyc=[]
    for v in range(N):
        if v in seen: continue
        c=[v]; seen.add(v); prev=None; cur=v
        while True:
            nx=[w for w in nb[cur] if w!=prev] or nb[cur]
            w=nx[0]
            if w==v: break
            c.append(w); seen.add(w); prev,cur=cur,w
        cyc.append(c)
    return cyc
cmd=["/opt/homebrew/bin/geng","-Cq",str(n)]+([resmod] if resmod else [])
tot=0; nont=0; hits=0
for line in subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line); tot+=1
    if traceable(adj,nn): continue
    nont+=1
    cyc=cover(adj,nn)
    if cyc is None: continue
    k=kappa(adj,nn); t=tree(adj,nn)
    if t-k<=maxgap:
        hits+=1; print("HIT",line.strip(),"kappa",k,"tree",t,"cover",cyc,flush=True)
print("n=%d %s: 2-connected graphs %d, non-traceable %d, non-traceable with a path-and-cycles cover and tree - kappa <= %d: %d"%(n,resmod or "",tot,nont,maxgap,hits),flush=True)
