# Brute-force test of Neon's Lemma H-Link on the abstract component structure.
import itertools, sys
def graphs_alpha2(k):
    out=[]
    pairs=list(itertools.combinations(range(k),2))
    for mask in range(1<<len(pairs)):
        E=[p for i,p in enumerate(pairs) if mask>>i&1]
        adj=[set() for _ in range(k)]
        for a,b in E: adj[a].add(b); adj[b].add(a)
        if any(not(b in adj[a] or c in adj[a] or c in adj[b]) for a,b,c in itertools.combinations(range(k),3)): continue
        out.append(E)
    return out
G2={k:graphs_alpha2(k) for k in range(0,4)}
MAXC=int(sys.argv[1]) if len(sys.argv)>1 else 7
def hp_pairs(n,adj,allowed):
    # set of (x,y) with a Hamiltonian path of the vertex set 'allowed' (bitmask) from x to y
    verts=[v for v in range(n) if allowed>>v&1]; res=set()
    for x in verts:
        dp={1<<x:1<<x}
        frontier=[1<<x]
        reach=[0]*(1<<n)
        reach[1<<x]=1<<x
        for m in range(1<<n):
            if m&~allowed or not m>>x&1 or not reach[m]: continue
            e=reach[m]
            while e:
                vb=e&-e; e^=vb; v=vb.bit_length()-1
                nb=adj[v]&allowed&~m
                while nb:
                    wb=nb&-nb; nb^=wb
                    reach[m|wb]|=wb
        e=reach[allowed]
        while e:
            vb=e&-e; e^=vb; res.add((x,vb.bit_length()-1))
    return res
def conn(n,adj,mask):
    if mask==0: return True
    s=mask&-mask; seen=s; fr=s
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
    return seen==mask
stats={"structures":0,"att1":0,"att2":0,"att3":0}; fails={1:[],2:[],3:[]}
def run(parts_N,parts_D,A0E,a0):
    # build C: vertices; returns
    idx=0; E=[]; A=[]; Nsets=[]; Dsets=[]
    A0=list(range(idx,idx+a0)); idx+=a0; E+=[(A0[a],A0[b]) for a,b in A0E]; A+=A0
    for (k,NE),d in zip(parts_N,parts_D):
        N=list(range(idx,idx+k)); idx+=k; E+=[(N[a],N[b]) for a,b in NE]
        D=list(range(idx,idx+d)); idx+=d; E+=list(itertools.combinations(D,2)); E+=[(x,y) for x in N for y in D]
        Nsets.append(N); Dsets.append(D); A+=N
    c=idx
    # joins between different parts of A
    groups=[A0]+Nsets
    for g1,g2 in itertools.combinations(groups,2): E+=[(x,y) for x in g1 for y in g2]
    sc=c; n=c+1
    adj=[0]*n
    for a,b in E: adj[a]|=1<<b; adj[b]|=1<<a
    for x in A: adj[x]|=1<<sc; adj[sc]|=1<<x
    Cmask=(1<<c)-1
    if not conn(n,adj,Cmask): return
    stats["structures"]+=1
    isclique=all(bin(adj[v]&Cmask).count("1")==c-1 for v in range(c))
    Aclique=all(adj[x]>>y&1 for x,y in itertools.combinations(A,2))
    pC=hp_pairs(n,adj,Cmask); pCs=hp_pairs(n,adj,Cmask|1<<sc)
    if c==1: pC=pC|{(0,0)}
    goodC=[0]*c; goodCs=[0]*c
    for x,y in pC:
        if x<c and y<c: goodC[x]|=1<<y
    for x,y in pCs:
        if x<c and y<c and x!=y: goodCs[x]|=1<<y
    Amask=0
    for x in A: Amask|=1<<x
    k13=(len(parts_N)==1 and parts_N[0][0]==1 and a0>=2 and not conn(n,adj,sum(1<<x for x in A0)))
    excl3=(sum(1 for k,_ in parts_N if k==1)==2 and a0>=2 and not conn(n,adj,sum(1<<x for x in A0)))  # shown impossible by Neon via F_{s2}
    def alpha2(mask):
        vs=[v for v in range(c) if mask>>v&1]
        return any(not adj[a]>>b&1 for a,b in itertools.combinations(vs,2))
    def threeconn(Na,Nb):
        # model: C + sa, sb, sc (clique) + o adjacent to all three
        m=c+4; a2=[adj[v]&Cmask for v in range(c)]+[0,0,0,0]; sa,sb,scc,o=c,c+1,c+2,c+3
        def add(u,v): a2[u]|=1<<v; a2[v]|=1<<u
        for v in range(c):
            if Na>>v&1: add(v,sa)
            if Nb>>v&1: add(v,sb)
            if Amask>>v&1: add(v,scc)
        for u,v in ((sa,sb),(sa,scc),(sb,scc),(o,sa),(o,sb),(o,scc)): add(u,v)
        full=(1<<m)-1
        for r in (1,2):
            for T in itertools.combinations(range(m),r):
                mm=full
                for v in T: mm&=~(1<<v)
                if not conn(m,a2,mm): return False
        return True
    for Na in range(1,1<<c):
        for Nb in range(1,1<<c):
            ok1=any(goodC[x]&Nb for x in range(c) if Na>>x&1)
            ok2=any(goodCs[x]&Nb for x in range(c) if Na>>x&1)
            need1=Aclique and not ok1
            need2=(not isclique) and not ok2
            ok3=ok1 or any(goodC[x]&Na for x in A) or any(goodC[x]&Nb for x in A)
            need3=(not excl3) and (not k13) and (not ok3) and alpha2(Amask) and alpha2(Na) and alpha2(Nb)
            if not (need1 or need2 or need3): continue
            if not threeconn(Na,Nb): continue
            desc=(a0,A0E,parts_N,parts_D,[v for v in range(c) if Na>>v&1],[v for v in range(c) if Nb>>v&1])
            if need1: fails[1].append(desc)
            if need2: fails[2].append(desc)
            if need3: fails[3].append(desc)
for t in range(0,4):
    for sizesN in itertools.product((1,2,3),repeat=t):
        if sum(1 for k in sizesN if k==1)>2: continue
        if list(sizesN)!=sorted(sizesN): continue
        for sizesD in itertools.product((1,2),repeat=t):
            for a0 in range(0,4):
                c=sum(sizesN)+sum(sizesD)+a0
                if c<1 or c>MAXC: continue
                for NE in itertools.product(*[G2[k] for k in sizesN]):
                    for A0E in G2[a0]:
                        run(list(zip(sizesN,NE)),list(sizesD),A0E,a0)
print("structures tested:",stats["structures"],"with |C| <=",MAXC)
for k in (1,2,3):
    print("H-Link (%d): failures %d"%(k,len(fails[k])))
    for d in fails[k][:6]: print("   ",d)
