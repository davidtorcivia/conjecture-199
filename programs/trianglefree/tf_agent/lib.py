# lib.py: small bitmask graph toolkit
import itertools, random, sys
def g6_decode(s):
    s=s.strip(); n=ord(s[0])-63; adj=[0]*n; bit=0
    data=[ord(c)-63 for c in s[1:]]
    for j in range(1,n):
        for i in range(j):
            if (data[bit//6]>>(5-bit%6))&1:
                adj[i]|=1<<j; adj[j]|=1<<i
            bit+=1
    return adj
def g6_encode(adj):
    n=len(adj); bits=[]
    for j in range(1,n):
        for i in range(j):
            bits.append((adj[i]>>j)&1)
    while len(bits)%6: bits.append(0)
    s=chr(n+63)
    for t in range(0,len(bits),6):
        v=0
        for b in bits[t:t+6]: v=v*2+b
        s+=chr(v+63)
    return s
def from_edges(n,edges):
    adj=[0]*n
    for a,b in edges:
        adj[a]|=1<<b; adj[b]|=1<<a
    return adj
def edges(adj):
    return [(i,j) for i in range(len(adj)) for j in range(i+1,len(adj)) if (adj[i]>>j)&1]
def bits(m):
    while m:
        l=m&-m; yield l.bit_length()-1; m^=l
def popc(x): return bin(x).count('1')
def andrasfai(k):
    n=3*k-1
    return from_edges(n,[(i,(i+d)%n) for i in range(n) for d in range(k,2*k)])
def blowup(adj,t):
    n=len(adj); E=[]
    for i,j in edges(adj):
        for a in range(t):
            for b in range(t): E.append((i*t+a,j*t+b))
    return from_edges(n*t,E)
def blowup_w(adj,w):
    n=len(adj); off=[0]
    for x in w: off.append(off[-1]+x)
    E=[]
    for i,j in edges(adj):
        for a in range(w[i]):
            for b in range(w[j]): E.append((off[i]+a,off[j]+b))
    return from_edges(off[-1],E)
def cycle(n): return from_edges(n,[(i,(i+1)%n) for i in range(n)])
def bip_control(k):
    # K_{k+2,k+2} minus a Hamilton cycle
    m=k+2; E=[]
    for i in range(m):
        for j in range(m):
            if j!=i and j!=(i+1)%m: E.append((i,m+j))
    return from_edges(2*m,E)
def is_conn_mask(adj,S):
    if S==0: return True
    seen=S&-S; fr=seen
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nw=adj[v]&S&~seen; seen|=nw; fr|=nw
    return seen==S
def is_bipartite(adj):
    n=len(adj); col=[-1]*n
    for s in range(n):
        if col[s]>=0: continue
        col[s]=0; st=[s]
        while st:
            v=st.pop()
            for w in bits(adj[v]):
                if col[w]<0: col[w]=1-col[v]; st.append(w)
                elif col[w]==col[v]: return False
    return True
def triangle_free(adj):
    return all(adj[i]&adj[j]==0 for i,j in edges(adj))
def alpha(adj):
    n=len(adj); best=[0]
    def rec(cand,size):
        if size+popc(cand)<=best[0]: return
        if cand==0:
            best[0]=size; return
        # pick vertex of max degree in cand
        v=max(bits(cand),key=lambda x:popc(adj[x]&cand))
        if popc(adj[v]&cand)<=1:
            # paths/matching: greedy optimal: count
            c=cand; s=size
            while c:
                u=(c&-c).bit_length()-1
                s+=1; c&=~((1<<u)|adj[u])
            if s>best[0]: best[0]=s
            return
        rec(cand&~((1<<v)|adj[v]),size+1)
        rec(cand&~(1<<v),size)
    rec((1<<n)-1,0); return best[0]
def max_indep_sets(adj):
    n=len(adj); a=alpha(adj); res=[]
    def rec(cand,cur,size,start):
        if size==a: res.append(cur); return
        if size+popc(cand)<a: return
        for v in bits(cand):
            if v<start: continue
            rec(cand&~((1<<v)|adj[v])&~((1<<(v+1))-1),cur|(1<<v),size+1,v+1)
    rec((1<<n)-1,0,0,0); return res
def kappa(adj):
    # vertex connectivity by max-flow (small graphs); brute force over pairs
    n=len(adj)
    def local(s,t):
        # max number of internally disjoint s-t paths, s,t nonadjacent; node-split unit flow via BFS augment
        # nodes: v_in=2v, v_out=2v+1
        cap={}
        def add(a,b,c):
            cap[(a,b)]=cap.get((a,b),0)+c; cap.setdefault((b,a),0)
        for v in range(n):
            add(2*v,2*v+1,n if v in(s,t) else 1)
            for w in bits(adj[v]): add(2*v+1,2*w,n)
        nb={}
        for (a,b) in cap: nb.setdefault(a,[]).append(b)
        flow=0; S=2*s+1; T=2*t
        while True:
            par={S:None}; q=[S]
            for a in q:
                for b in nb.get(a,[]):
                    if b not in par and cap[(a,b)]>0:
                        par[b]=a; q.append(b)
                if T in par: break
            if T not in par: return flow
            b=T
            while par[b] is not None:
                a=par[b]; cap[(a,b)]-=1; cap[(b,a)]+=1; b=a
            flow+=1
    best=n-1
    for s in range(n):
        for t in range(s+1,n):
            if not (adj[s]>>t)&1:
                best=min(best,local(s,t))
    return best
def tree_number(adj,limit=None):
    """max induced tree size (exhaustive growth with exclusion). If limit given, return as soon as a tree of size>=limit found."""
    n=len(adj); best=[0]; 
    class Found(Exception): pass
    def grow(T,nbr1,excl,size):
        # T tree mask; nbr1: vertices outside T with exactly one nbr in T (candidates), excl: forbidden
        if size>best[0]:
            best[0]=size
            if limit and size>=limit: raise Found
        cand=nbr1&~excl
        # bound
        if size+popc(cand)<=best[0] and False: return
        ex=excl
        for v in bits(cand):
            # add v
            T2=T|(1<<v)
            # recompute nbr1 for T2: vertices outside with exactly one nbr in T2
            # maintain counts via masks: once = seen once, twice = seen >=2
            pass
        return
    # simpler: maintain (once,twice) masks
    def rec(T,once,twice,excl,size):
        if size>best[0]:
            best[0]=size
            if limit and size>=limit: raise Found
        cand=once&~twice&~T&~excl
        ex=excl
        for v in bits(cand):
            a=adj[v]
            rec(T|(1<<v),once|a,twice|(once&a),ex,size+1)
            ex|=1<<v
    try:
        ex0=0
        for r in range(n):
            rec(1<<r,adj[r],0,ex0,1)
            ex0|=1<<r
    except Found:
        pass
    return best[0]
def random_tf(n,p,rng):
    adj=[0]*n
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    rng.shuffle(pairs)
    for i,j in pairs:
        if rng.random()<p and adj[i]&adj[j]==0:
            adj[i]|=1<<j; adj[j]|=1<<i
    return adj
def show(adj):
    for i,a in enumerate(adj): print(i,sorted(bits(a)))
