# Real-graph control for Theorem W and for every row of the M* LPs.
# Generate graphs that are kappa-connected with tree <= kappa+2 and NOT 1-tough, find every minimum critical cutset S
# (c(G-S) = |S|+1, |S| minimum), and assert on the true data:
#   W1  any two vertices of W = S_sat u U_kappa share a component, symmetric difference <= kappa
#   W2  |W| <= 2kappa-1 (<= 2kappa-2 if p>=1);  q+Delta <= kappa-1 (<= kappa-2 if p>=1)
#   W3  every component is a clique complete to its saturated attachments; >=1 saturated attachment (>=2 if p>=1)
#   I2  d(v) >= 3 for all v in S (kappa >= 3);   I4  adjacent pairs: sym.diff <= kappa; non-adjacent sharing: <= kappa-1
#   LP  all rows of the basic LP and, for every theta, of the sharper LP, evaluated on the true histogram and class sizes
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
def tree_num(adj,n,cap):
    best=1; seen=set()
    stack=[(1<<v,1) for v in range(n)]
    for m,_ in stack: seen.add(m)
    while stack:
        mask,size=stack.pop()
        if size>best:
            best=size
            if best>cap: return best
        cand=0; m=mask
        while m:
            v=(m&-m).bit_length()-1; m&=m-1; cand|=adj[v]
        cand&=~mask
        while cand:
            v=(cand&-cand).bit_length()-1; cand&=cand-1
            if bin(adj[v]&mask).count("1")==1:
                nm=mask|1<<v
                if nm not in seen: seen.add(nm); stack.append((nm,size+1))
    return best
def kappa(adj,n):
    full=(1<<n)-1
    if all(bin(a).count("1")==n-1 for a in adj): return n-1
    for k in range(0,n-1):
        for S in itertools.combinations(range(n),k):
            m=full
            for v in S: m&=~(1<<v)
            if len(comps(adj,m))>1: return k
    return n-1
def check(adj,n,kap,stats):
    full=(1<<n)-1; best=None; crit=[]
    for A in range(1,full):
        sz=bin(A).count("1")
        if best is not None and sz>best: continue
        cs=comps(adj,full&~A)
        if len(cs)==sz+1:
            if best is None or sz<best: best=sz; crit=[]
            crit.append((A,cs))
    if best is None: return False
    for A,cs in crit:
        Sv=[v for v in range(n) if A>>v&1]; s=len(Sv)
        C={v:frozenset(i for i,c in enumerate(cs) if adj[v]&c) for v in Sv}
        d={v:len(C[v]) for v in Sv}
        assert all(d[v]<=kap+1 for v in Sv), "I1 star"
        sat=[v for v in Sv if d[v]==kap+1]; U=[v for v in Sv if d[v]==kap]; low=[v for v in Sv if d[v]<kap]
        r,q,p=len(sat),len(U),len(low); Dl=sum(kap+1-d[z]-1 for z in low); W=sat+U
        if kap>=3: assert all(d[v]>=3 for v in Sv), ("I2",d)
        for x,y in itertools.combinations(Sv,2):
            sd=len(C[x]^C[y])
            if adj[x]>>y&1: assert sd<=kap, "I4 adjacent"
            elif C[x]&C[y]: assert sd<=kap-1, "I4 sharing"
        for x,y in itertools.combinations(W,2):
            assert C[x]&C[y], "W1 intersect"; assert len(C[x]^C[y])<=kap, "W1 diff"
        assert r+q<=2*kap-1 and (p==0 or r+q<=2*kap-2), "W2 size"
        assert q+Dl<=kap-1 and (p==0 or q+Dl<=kap-2), "W2 q+Delta"
        assert r>=kap+Dl, "r >= kappa+Delta"
        if kap>=5: assert Dl<=kap-3
        hist=[]
        for i,c in enumerate(cs):
            vs=[v for v in range(n) if c>>v&1]
            assert all(adj[a]>>b&1 for a in vs for b in vs if a<b), "W3 clique"
            sa=[v for v in sat if i in C[v]]
            assert all(adj[v]&c==c for v in sa), "W3 complete"
            assert len(sa)>=1 and (p==0 or len(sa)>=2), "W3 sat attachments"
            a=len(sa); b=sum(1 for v in U if i in C[v]); t=sum(1 for v in low if i in C[v])
            assert a+b+t>=kap; hist.append((i,a,b,t))
        # basic LP rows
        D1 = kap if kap%2==0 else kap-1; D2 = kap if kap%2==1 else kap-1
        assert sum(a for _,a,b,t in hist)==r*(kap+1) and sum(b for _,a,b,t in hist)==q*kap and sum(t for _,a,b,t in hist)==p*kap-Dl
        assert 2*sum(a*(r-a) for _,a,b,t in hist)<=D1*r*(r-1), "Plotkin sat"
        assert 2*sum(b*(q-b) for _,a,b,t in hist)<=D1*q*(q-1), "Plotkin U"
        assert sum(a*(q-b)+(r-a)*b for _,a,b,t in hist)<=D2*r*q, "Plotkin cross"
        # sharper LP rows
        if p>=1:
            tC={i:t for i,a,b,t in hist}
            dmin=max(3,kap-Dl+p-1); om=None
            for dd in range(dmin,kap):
                Dm=kap if (dd+1)%2==0 else kap-1
                val=(kap+1+dd-Dm)//2; om=val if om is None else min(om,val)
            for u in sat:
                for z in low:
                    if C[u]&C[z]: assert len(C[u]&C[z])>=om, ("overlap",len(C[u]&C[z]),om)
            g={u:max(tC[i] for i in C[u]) for u in sat}
            for theta in range(2,p+2):
                H=[u for u in sat if g[u]>=theta]; L=[u for u in sat if 1<=g[u]<theta]
                assert sum(sum(tC[i] for i in C[u]) for u in H)>=om*theta*len(H), "class H"
                assert sum(sum(tC[i] for i in C[u]) for u in L)>=om*len(L), "class L"
            stats['with_low']+=1
        # Lemma (*) for every saturated u:  kappa r + (kappa+1) q + 2 Delta + 2 T(u) <= 2 kappa^2 - kappa
        tC2={i:t for i,a,b,t in hist}
        for u in sat:
            Tu=sum(tC2[i] for i in C[u])
            assert kap*r+(kap+1)*q+2*Dl+2*Tu<=2*kap*kap-kap, ("star",kap,r,q,Dl,Tu)
            stats['star_checked']=stats.get('star_checked',0)+1
        # Non-toucher lemma for every low z with at least one saturated non-toucher
        D1 = kap if kap%2==0 else kap-1
        for z in low:
            Wz=[u for u in sat if C[u]&C[z]]; Vz=[u for u in sat if not (C[u]&C[z])]
            if not Vz: continue
            dz=d[z]; Dm=kap if (dz+1)%2==0 else kap-1; omz=(kap+1+dz-Dm)//2
            for u in Wz: assert omz<=len(C[u]&C[z])<=D1//2, ("NT(a)",len(C[u]&C[z]),omz,D1//2)
            mu=kap+2-len(Vz)-p-q
            assert mu*(s-dz-kap)<=len(Wz)*(D1//2-omz), ("NT(b)",mu,s,dz,kap,len(Wz),D1//2-omz)
            stats['nt_checked']=stats.get('nt_checked',0)+1
        # (W2) exact, and L2 in its any-s form (true max t_C in place of p-3-j')
        w_=r+q; sbt=sum((a+b)*t for _,a,b,t in hist); tmax=max([t for _,a,b,t in hist]+[0])
        assert kap*w_*w_-(2*kap*kap-3*kap-2*Dl)*w_-2*r*kap+2*sbt<=0, ("W2",kap,r,q,p,Dl,sbt)
        assert kap*w_*w_-(2*kap*kap-3*kap-2*Dl)*w_-2*r*kap+2*(kap-tmax)*(p*kap-Dl)<=0, ("L2",kap,r,q,p,Dl,tmax)
        stats['w2_checked']=stats.get('w2_checked',0)+1
        # L1 in its any-s form: every saturated u misses low weight >= kappa (s-2kappa+1) + Delta + p + q
        for u in sat:
            missed=sum(d[z]+1 for z in low if not (C[u]&C[z]))
            assert missed>=kap*(s-2*kap+1)+Dl+p+q, ("L1",missed,kap,s,Dl,p,q)
        # L4: for every low z with non-touchers and every saturated toucher u0
        iota=kap+1-D1//2; Eexc=r-kap-Dl
        for z in low:
            Wz=[u for u in sat if C[u]&C[z]]; Vz=[u for u in sat if not (C[u]&C[z])]
            if not Vz: continue
            for u0 in Wz:
                m0=len(C[u0]&C[z])
                assert len(Vz)*m0<=(kap-1)*(kap+1-m0)+Eexc-(r-1)*(iota-m0), ("L4",len(Vz),m0,kap,r,Dl)
                stats['l4_checked']=stats.get('l4_checked',0)+1
            # L3 ingredients: pinning and containment for tight z (gap 0), saturated and degree-kappa touchers
            dz=d[z]; Dm=kap if (dz+1)%2==0 else kap-1; omz=(kap+1+dz-Dm)//2
            if D1//2-omz==0:
                for u0 in Wz:
                    assert len(C[u0]&C[z])==D1//2
                    for v0 in Vz: assert (C[u0]-C[z])<=C[v0], "containment sat"
                for x in U:
                    if C[x]&C[z]:
                        for v0 in Vz: assert (C[x]-C[z])<=C[v0], ("containment degree-kappa toucher",kap,dz)
                        stats['l3_utoucher']=stats.get('l3_utoucher',0)+1
                    elif kap%2==0:
                        for u0 in Wz: assert (C[u0]-C[z])<=C[x], "degree-kappa non-toucher contains outside parts"
                        stats['l3_unontoucher']=stats.get('l3_unontoucher',0)+1
                stats['l3_checked']=stats.get('l3_checked',0)+1
        stats['cutsets']+=1; stats['maxs_minus_2k']=max(stats['maxs_minus_2k'],s-2*kap)
        stats['shapes'].add((kap,s,r,q,p,Dl,tuple(sorted(bin(c).count("1") for c in cs))))
    return True
def gen(kap):
    # S plus clique components, random attachments, random S-S edges, then small random perturbations
    s=random.randint(kap,min(2*kap,kap+3)); sizes=[random.choice([1,1,1,2,2,3]) for _ in range(s+1)]
    n=s+sum(sizes)
    if n>14: return None
    adj=[0]*n; cur=s; compv=[]
    for sz in sizes:
        vs=list(range(cur,cur+sz)); cur+=sz; compv.append(vs)
        for a in vs:
            for b in vs:
                if a!=b: adj[a]|=1<<b
    for vs in compv:
        att=random.sample(range(s),random.randint(kap,min(s,kap+1)))
        for v in att:
            for c in (vs if random.random()<0.8 else random.sample(vs,random.randint(1,len(vs)))):
                adj[v]|=1<<c; adj[c]|=1<<v
    pe=random.choice([0.2,0.5,0.8,1.0])
    for a in range(s):
        for b in range(a+1,s):
            if random.random()<pe: adj[a]|=1<<b; adj[b]|=1<<a
    for _ in range(random.choice([0,0,1,2])):
        a,b=random.sample(range(n),2); adj[a]^=1<<b; adj[b]^=1<<a
    return n,adj
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
stats={'graphs':0,'cutsets':0,'with_low':0,'maxs_minus_2k':-99,'shapes':set()}; tried=0
import time; t0=time.time()
while time.time()-t0<float(sys.argv[2] if len(sys.argv)>2 else 240):
    kap=random.choice([2,3,3,4,4,5]); g=gen(kap); tried+=1
    if g is None: continue
    n,adj=g
    if len(comps(adj,(1<<n)-1))!=1: continue
    if min(bin(a).count("1") for a in adj)<kap: continue
    if kappa(adj,n)!=kap: continue
    if tree_num(adj,n,kap+2)>kap+2: continue
    if check(adj,n,kap,stats): stats['graphs']+=1
sh=stats.pop('shapes')
print("tried",tried,stats,"distinct shapes",len(sh))
print("examples with low vertices:",[x for x in sorted(sh) if x[4]>0][:12])
print("largest s-2kappa:",stats['maxs_minus_2k'])
