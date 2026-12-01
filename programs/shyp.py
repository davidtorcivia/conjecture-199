# For non-traceable split graphs (m <= k) that are I-hypotraceable (G - x traceable for every independent x):
# how short is the longest cycle of the dummy graph B_d?   s := n - (length/2), n = k+1.   Is s = 1 always?
# Also: when s = 1 with outside vertices x0 in I, y0 in K: are x0 and y0 adjacent?
import sys, itertools
from collections import Counter
exec(open('note63_split.py').read().split("t1=t1nv=0")[0])
exec(open('linkhall.py').read().split("def nu(")[0].split("def pc")[1].join(["def pc",""]) if False else "")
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
def split_adj(rows,k,m,skip=None):
    xs=[x for x in range(m) if x!=skip]; n=k+len(xs); adj=[0]*n
    for u in range(k):
        adj[u]|=((1<<k)-1)&~(1<<u)
        for i,x in enumerate(xs):
            if rows[u]>>x&1: adj[u]|=1<<(k+i); adj[k+i]|=1<<u
    return adj,n
cnt=Counter(); ex={}
for arg in sys.argv[1:]:
    k,m=[int(v) for v in arg.split(',')]
    for rows in itertools.combinations_with_replacement(range(1<<m),k):
        col=[sum(r>>x&1 for r in rows) for x in range(m)]
        if min(col)==0: continue
        adj,n=split_adj(rows,k,m)
        if traceable(adj,n): continue
        if not all(traceable(*split_adj(rows,k,m,skip=x)) for x in range(m)): continue
        full=(1<<n)-1
        tough=all(comps_count(adj,full&~S)<=pc(S)+1 for S in range(1,full))
        N=2*(k+1); b=[0]*N
        def addb(x,y): b[x]|=1<<(k+1+y); b[k+1+y]|=1<<x
        for u in range(k):
            for x in range(m):
                if rows[u]>>x&1: addb(x,u)
            for d in range(m,k+1): addb(d,u)
        for x in range(k+1): addb(x,k)
        L,sets=longest_cycles(b,N); s=(k+1)-L//2
        adjout=None
        if s==1:
            flags=set()
            for sm in sets:
                out=((1<<N)-1)&~sm
                x0=[v for v in range(k+1) if out>>v&1][0]; y0=[v for v in range(k+1,N) if out>>v&1][0]
                flags.add(bool(b[x0]>>y0&1))
            adjout=tuple(sorted(flags))
        key=(k,m,"count condition holds" if tough else "count condition fails","s=%d"%s,adjout)
        cnt[key]+=1
        if key not in ex: ex[key]=[bin(r)[2:].zfill(m) for r in rows]
for key in sorted(cnt,key=str): print(key,cnt[key],ex[key])
