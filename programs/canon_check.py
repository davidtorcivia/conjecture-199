# Canonical-form reduction, tested on all small non-traceable graphs (no hypothesis needed for the mechanism).
# Capacities m: V -> {1..n}, n = "free".  cap-traceable(G, m): a spanning walk visiting v at most m(v) times.
# 1. saturate: raise capacities greedily while the graph stays non-cap-traceable  -> maximal m.
# 2. Rep = {m(v) < n} (one more visit of v makes it traceable), Cap = {m(v) = n}; zones = components of G[Cap].
# 3. quotient Q: contract each zone to one vertex z (capacity 1) and make N(zone) a clique; Rep keeps its capacities.
# Claims checked:  (a) for every v in Rep: G with m(v)+1 is cap-traceable;   (b) Q with its capacities is NOT cap-traceable;
#                  (c) Q with capacity +1 at any Rep vertex IS cap-traceable; (d) zone vertices are simplicial and pairwise non-adjacent;
#                  (e) no simplicial vertex of G lies in Rep.
import sys, subprocess, itertools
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
def captrace(adj,n,m):
    # normal form: between first visits the walk follows a path, so no vertex needs more than n visits
    cap=[min(c,n) for c in m]; base=[c+1 for c in cap]
    pw=[1]*n
    for i in range(1,n): pw[i]=pw[i-1]*base[i-1]
    def cnt(code,i): return (code//pw[i])%base[i]
    seen=set(); stack=[]
    for v in range(n): seen.add((pw[v],v)); stack.append((pw[v],v))
    while stack:
        code,v=stack.pop()
        if all(cnt(code,i)>0 for i in range(n)): return True
        nb=adj[v]
        while nb:
            w=(nb&-nb).bit_length()-1; nb&=nb-1
            if cnt(code,w)<cap[w]:
                st=(code+pw[w],w)
                if st not in seen: seen.add(st); stack.append(st)
    return False
def comps(adj,mask):
    out=[]
    while mask:
        seen=mask&-mask; fr=seen
        while fr:
            v=(fr&-fr).bit_length()-1; fr&=fr-1
            x=adj[v]&mask&~seen; seen|=x; fr|=x
        out.append(seen); mask&=~seen
    return out
tot=0; allcap=0; sizes=[]; zempty=0
for line in subprocess.Popen(["/opt/homebrew/bin/geng","-cq",str(n)],stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line)
    m=[1]*nn
    if captrace(adj,nn,m): continue
    tot+=1
    ch=True
    while ch:
        ch=False
        for v in range(nn):
            while m[v]<nn:
                m[v]+=1
                if captrace(adj,nn,m): m[v]-=1; break
                ch=True
    rep=[v for v in range(nn) if m[v]<nn]; capv=[v for v in range(nn) if m[v]==nn]
    for v in rep:
        m2=m[:]; m2[v]+=1
        assert captrace(adj,nn,m2),("(a)",line,m,v)
        N=[u for u in range(nn) if adj[v]>>u&1]
        assert not all(adj[a]>>b&1 for a,b in itertools.combinations(N,2)),("(e) simplicial repeat vertex",line,v)
    if not rep: allcap+=1; continue
    if not capv: zempty+=1
    zones=comps(adj,sum(1<<v for v in capv)); idx={v:i for i,v in enumerate(rep)}; N2=len(rep)+len(zones)
    q=[0]*N2
    for a in rep:
        for b in rep:
            if a!=b and adj[a]>>b&1: q[idx[a]]|=1<<idx[b]
    for zi,Zm in enumerate(zones):
        nb=0; cc=Zm
        while cc:
            v=(cc&-cc).bit_length()-1; cc&=cc-1; nb|=adj[v]
        nbl=[idx[v] for v in rep if nb>>v&1]
        for a in nbl:
            q[len(rep)+zi]|=1<<a; q[a]|=1<<(len(rep)+zi)
            for b in nbl:
                if a!=b: q[a]|=1<<b
    mq=[m[v] for v in rep]+[1]*len(zones)
    assert not captrace(q,N2,mq),("(b) quotient traceable",line,m,rep)
    for i in range(len(rep)):
        m3=mq[:]; m3[i]+=1
        assert captrace(q,N2,m3),("(c)",line,m,rep,i)
    for zi in range(len(zones)):
        z=len(rep)+zi; Nz=[u for u in range(N2) if q[z]>>u&1]
        assert all(q[a]>>b&1 for a,b in itertools.combinations(Nz,2)) and all(u<len(rep) for u in Nz),("(d)",line)
    sizes.append((nn,N2))
print("n=%d: non-traceable graphs %d; saturated with no repeat vertex at all %d; canonical quotients checked %d: claims (a)-(e) hold; quotient smaller than the graph in %d cases; Z empty (every vertex a repeat vertex, graph returned unchanged) in %d cases"%(n,tot,allcap,len(sizes),sum(1 for a,b in sizes if b<a),zempty),flush=True)
