import sys, itertools, collections
def dec(g):
    n=ord(g[0])-63; adj=[0]*n; k=0
    for j in range(1,n):
        for i in range(j):
            if (ord(g[1+k//6])-63)>>(5-k%6)&1: adj[i]|=1<<j; adj[j]|=1<<i
            k+=1
    return n,adj
pc=lambda x: bin(x).count("1")
res=collections.defaultdict(collections.Counter)
tot=collections.Counter(); ex={}
for line in sys.stdin:
    if not line.startswith("KEEP"): continue
    parts=line.split(); g=parts[1]; kap=int(parts[2].split("=")[1]); alpha=int(parts[3].split("=")[1])
    if kap!=3: continue
    n,adj=dec(g); full=(1<<n)-1
    # prime?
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
    indep=[m for m in range(1<<n) if all(not (adj[v]&m) for v in range(n) if m>>v&1)]
    best=None
    for I in indep:
        if pc(I)!=alpha: continue
        H=[v for v in range(n) if not I>>v&1]; Hm=full&~I
        non=0; bad=0
        for u,v in itertools.combinations(H,2):
            if not adj[u]>>v&1:
                non+=1
                if not (adj[u]&adj[v]&I): bad+=1
        aH=max(pc(m) for m in indep if m&~Hm==0)
        key=(bad,non,aH)
        if best is None or key<best: best=key
    cls="prime" if prime else "nonprime"
    tot[cls]+=1
    res[cls]["bad=%d"%best[0]]+=1; res[cls]["nonedges=%d"%best[1]]+=1; res[cls]["alphaH=%d"%best[2]]+=1
    if best[0]>0 and (cls,"bad") not in ex: ex[(cls,"bad")]=(g,best)
for cls in tot:
    print(cls,tot[cls])
    for key in ("bad","nonedges","alphaH"):
        print("  ",key,sorted((int(k.split("=")[1]),v) for k,v in res[cls].items() if k.startswith(key)))
print("examples with bad pairs:",ex)
