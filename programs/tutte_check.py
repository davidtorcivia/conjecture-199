# Controls for Theorem PC (path-and-cycles cover).
# 1. Tutte machinery: brute-force "has a 2-factor" versus min over disjoint (S,T) of
#    delta = 2|S| - 2|T| + sum_{t in T} d_{H-S}(t) - q(S,T);  on a barrier with |T| minimum then |S| maximum assert T1, T2.
# 2. The chain of the proof on near-misses (graphs whose G+ has NO 2-factor): inequalities (1), (2), the double count (d) and
#    A <= sum |N_S(D_t)| use no tree hypothesis and must hold; report which of (a), (b), (c) fail.
import random, itertools, sys
def comps(adj,mask):
    out=[]
    while mask:
        st=mask&-mask; seen=st; fr=st
        while fr:
            v=(fr&-fr).bit_length()-1; fr&=fr-1
            nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
        out.append(seen); mask&=~seen
    return out
def pc(x): return bin(x).count("1")
def has_2factor(adj,n):
    edges=[(a,b) for a in range(n) for b in range(a+1,n) if adj[a]>>b&1]
    deg=[0]*n
    def rem_ok(i):
        # every vertex must still be able to reach degree 2
        for v in range(n):
            need=2-deg[v]
            if need>0:
                avail=sum(1 for (a,b) in edges[i:] if (a==v or b==v) and deg[a]<2 and deg[b]<2)
                if avail<need: return False
        return True
    def go(i):
        if all(d==2 for d in deg): return True
        if i==len(edges) or not rem_ok(i): return False
        a,b=edges[i]
        if deg[a]<2 and deg[b]<2:
            deg[a]+=1; deg[b]+=1
            if go(i+1): return True
            deg[a]-=1; deg[b]-=1
        return go(i+1)
    return go(0)
def delta(adj,n,S,T):
    full=(1<<n)-1; rest=full&~S&~T
    d=2*pc(S)-2*pc(T)
    t=T
    while t:
        v=(t&-t).bit_length()-1; t&=t-1
        d+=pc(adj[v]&~S)
    q=0; info=[]
    for C in comps(adj,rest):
        k=0; c=C
        while c:
            v=(c&-c).bit_length()-1; c&=c-1
            k+=pc(adj[v]&T)
        info.append((C,k)); q+=k&1
    return d-q, info
def all_pairs(n):
    for S in range(1<<n):
        restmask=((1<<n)-1)&~S
        T=restmask
        while True:
            yield S,T
            if T==0: break
            T=(T-1)&restmask
def best_barrier(adj,n,require=None):
    best=None
    for S,T in all_pairs(n):
        if require is not None and not (S>>require&1): continue
        d,info=delta(adj,n,S,T)
        if d<0:
            key=(pc(T),-pc(S))
            if best is None or key<best[0]: best=(key,S,T,d,info)
    return best
def mindelta(adj,n): return min(delta(adj,n,S,T)[0] for S,T in all_pairs(n))
random.seed(1)
# ---- control 1
tested=0; nof=0
for trial in range(400):
    n=random.randint(4,8); p=random.choice([0.3,0.4,0.5,0.6])
    adj=[0]*n
    for a in range(n):
        for b in range(a+1,n):
            if random.random()<p: adj[a]|=1<<b; adj[b]|=1<<a
    h=has_2factor(adj,n); md=mindelta(adj,n)
    assert h==(md>=0), ("Tutte mismatch",n,adj,h,md)
    tested+=1
    if not h:
        nof+=1; key,S,T,d,info=best_barrier(adj,n)
        assert d%2==0
        ts=[v for v in range(n) if T>>v&1]
        assert all(not (adj[a]>>b&1) for a in ts for b in ts), "T1 independent"
        for t in ts:
            for C,k in info:
                e=pc(adj[t]&C)
                assert e<=1, "T1 one edge per component"
                if e==1: assert k%2==1, "T1 touched components are odd"
        assert pc(T)>=pc(S)+1+sum(k//2 for C,k in info), "T2"
print("control 1: graphs",tested,"without 2-factor",nof,": Tutte criterion and T1, T2 hold",flush=True)
# ---- control 2
def chain(adj,n,kap,name,target):
    # G+ = G + z (index n); barrier with z in S+ ; target = 2 (deficiency -4 in G) for PC, or analyse G itself with target = 1
    if target==2:
        adjp=[a|(1<<n) for a in adj]+[(1<<n)-1]; bb=best_barrier(adjp,n+1,require=n)
        if bb is None: print(name,": G+ has a 2-factor (or no barrier contains z)"); return
        key,Sp,T,d,info=bb; S=Sp&~(1<<n); info=[(C,k) for C,k in info]
    else:
        bb=best_barrier(adj,n)
        if bb is None: print(name,": G has a 2-factor"); return
        key,S,T,d,info=bb
    ts=[v for v in range(n) if T>>v&1]; ss=[v for v in range(n) if S>>v&1]
    C1=[C for C,k in info if k==1]; C2=[(C,k) for C,k in info if k>=2]
    assert pc(T)>=pc(S)+target+sum(k//2 for C,k in info), "(1)"
    D={}
    for t in ts:
        m=1<<t
        for C in C1:
            if adj[t]&C: m|=C
        D[t]=m
    c={t:sum(pc(adj[t]&C) for C,k in C2) for t in ts}
    NS={t:pc(reduce_or(adj,D[t])&S) for t in ts}
    if len(ts)>=2: assert all(NS[t]+c[t]>=kap for t in ts), ("(2)",NS,c,kap)
    Dset={s:frozenset(t for t in ts if adj[s]&D[t]) for s in ss}
    assert sum(NS[t]+c[t] for t in ts)==sum(len(Dset[s]) for s in ss)+sum(k for C,k in C2), "(d) double count"
    sat=[s for s in ss if len(Dset[s])==kap+1]; over=[s for s in ss if len(Dset[s])>kap+1]
    fails=[]
    if over: fails.append("(a) fails: |D(s)| = %s"%sorted(set(len(Dset[s]) for s in over)))
    big=[s for s in ss if len(Dset[s])>=kap+1]
    for u in big:
        A=sum(len(Dset[u]&Dset[v]) for v in big); assert A<=sum(NS[t] for t in Dset[u]), "A <= sum |N_S(D_t)|"
    if any(not Dset[u]&Dset[v] for u,v in itertools.combinations(big,2)): fails.append("(c) fails: disjoint pair")
    if any(len(Dset[u]^Dset[v])>kap for u,v in itertools.combinations(big,2)): fails.append("(c) fails: symmetric difference > kappa")
    print(name,": barrier |S|=%d |T|=%d delta=%d; vertices with |D(s)| >= kappa+1: %d; (1),(2),(d),A-bound hold; %s"%(pc(S),pc(T),d,len(big),fails if fails else "no failure of (a)-(c)"),flush=True)
def reduce_or(adj,mask):
    r=0; m=mask
    while m:
        v=(m&-m).bit_length()-1; m&=m-1; r|=adj[v]
    return r&~mask
def Kab(a,b):
    n=a+b; adj=[0]*n
    for i in range(a):
        for j in range(a,n): adj[i]|=1<<j; adj[j]|=1<<i
    return n,adj
for kap in (3,4):
    n,adj=Kab(kap,kap+2); chain(adj,n,kap,"K_{%d,%d} (tree = kappa+3), G+"%(kap,kap+2),2)
for kap in (3,4,5):
    n,adj=Kab(kap,kap+1); chain(adj,n,kap,"K_{%d,%d} (tree = kappa+2), G itself, deficiency -2"%(kap,kap+1),1)
# K_{kappa,kappa+1} with G+: must have a 2-factor
for kap in (3,4):
    n,adj=Kab(kap,kap+1); chain(adj,n,kap,"K_{%d,%d}, G+"%(kap,kap+1),2)
