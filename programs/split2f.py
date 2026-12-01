# Is the "minimum 2-factor" structure of Neon notes 35/36 (Parts (2), (3) + addendum) consistent with the split-graph conditions?
# Split graph G=(K,I), |K|=k, |I|=m<=k-1: d_K(x)>=kap, d_I(u)<=kap+1, |N_I(u) xor N_I(v)|<=kap, d_K(x)<=floor((k+m)/2)-1.
# G+ = G + universal z.  2-factor: C1 (contains z and all K+-edges), plus alternating cycles.
import sys, itertools, time, os
CTRL=os.environ.get('CTRL','')
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
kap=int(sys.argv[1]); kmax=int(sys.argv[2])
def parts(total,minp):      # partitions of total into parts >= minp (non-increasing)
    def rec(rem,mx):
        if rem==0: yield []; return
        for p in range(min(rem,mx),minp-1,-1):
            for rest in rec(rem-p,p): yield [p]+rest
    return rec(total,total)
def comps(total,nparts):    # compositions of total into nparts parts >= 0
    if nparts==1: yield [total]; return
    for a in range(total+1):
        for rest in comps(total-a,nparts-1): yield [a]+rest
def solve(k,m,runs,alts):
    # runs: lengths l_1..l_p (l_1 = 1 is z); alts: list of q_j
    Kn=0; In=0; R=[]; Y=[]
    for i,l in enumerate(runs):
        if i==0: R.append(['z'])
        else: R.append(list(range(Kn,Kn+l))); Kn+=l
    p=len(runs)
    for i in range(p): Y.append(In); In+=1
    alt=[]
    for q in alts:
        cs=list(range(Kn,Kn+q)); Kn+=q; xs=list(range(In,In+q)); In+=q; alt.append((cs,xs))
    assert Kn==k and In==m
    top=[0]
    A={}
    for u in range(k):
        for x in range(m): top[0]+=1; A[(u,x)]=top[0]
    s=Cadical153()
    def card(kind,lits,b):
        c=getattr(CardEnc,kind)(lits=lits,bound=b,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],c.nv)
        for cl in c.clauses: s.add_clause(cl)
    for x in range(m):
        card('atleast',[A[(u,x)] for u in range(k)],kap)
        if 'A' not in CTRL and 'D' not in CTRL: card('atmost',[A[(u,x)] for u in range(k)],(k+m)//2-1)
    for u in range(k): card('atmost',[A[(u,x)] for x in range(m)],kap+1)
    for u,v in itertools.combinations(range(k),2):
        xs=[]
        for x in range(m):
            top[0]+=1; d=top[0]; xs.append(d); a,b=A[(u,x)],A[(v,x)]
            s.add_clause([-a,b,d]); s.add_clause([a,-b,d])
        card('atmost',xs,kap)
    def req(u,x):
        if u!='z': s.add_clause([A[(u,x)]])
    # 2-factor edges on C1: y_i between last of R_i and first of R_{i+1}
    for i in range(p):
        req(R[i][-1],Y[i]); req(R[(i+1)%p][0],Y[i])
    for cs,xs in alt:
        q=len(cs)
        for t in range(q): req(cs[t],xs[t]); req(cs[(t+1)%q],xs[t])
    Ialt=[x for cs,xs in alt for x in xs]
    Eminus=[r[t] for r in R for t in range(len(r)-1)]; Eplus=[r[t+1] for r in R for t in range(len(r)-1)]
    assert 'z' not in Eminus+Eplus
    for x in Ialt:
        for u in set(Eminus+Eplus):
            if 'A' not in CTRL: s.add_clause([-A[(u,x)]])
    tv=[]
    for i in range(1,p):
        if len(R[i])!=1: continue
        v=R[i][0]; top[0]+=1; T=top[0]; tv.append(T)
        for x in Ialt: s.add_clause([-A[(v,x)],T])
        s.add_clause([-T]+[A[(v,x)] for x in Ialt])
        vplus=Y[i]; vminus=Y[(i-1)%p]
        # next K-edge start clockwise after v, previous K-edge end before v
        anext=None
        for d in range(1,p+1):
            r=R[(i+d)%p]
            if len(r)>=2: anext=r[0]; break
        bprev=None
        for d in range(1,p+1):
            r=R[(i-d)%p]
            if len(r)>=2: bprev=r[-1]; break
        if 'A' in CTRL or 'B' in CTRL: continue
        for b in Eplus: s.add_clause([-T,-A[(b,vplus)]])
        for a in Eminus: s.add_clause([-T,-A[(a,vminus)]])
        for a in Eminus:
            if a!=anext: s.add_clause([-T,-A[(a,vplus)]])
        for b in Eplus:
            if b!=bprev: s.add_clause([-T,-A[(b,vminus)]])
    if 'A' not in CTRL:
        if not tv: return None
        s.add_clause(tv)
    if s.solve():
        mdl=set(l for l in s.get_model() if l>0)
        return [[x for x in range(m) if A[(u,x)] in mdl] for u in range(k)],R,Y,alt
    return None
t0=time.time()
for k in range(kap+1,kmax+1):
    for m in range(max(2,kap),k):
        e=k+1-m; nlay=0; found=None
        for p in range(1,m+1):
            rest=m-p
            if rest<2: continue          # need at least one alternating cycle (r >= 2), each with >= 2 I-vertices
            # runs: l_1=1 (z), others >=1, sum(l_i - 1) = e over i>=2
            if p==1: continue            # then the only run is z's and there are no K+-edges, but e>=2
            for extra in comps(e,p-1):
                runs=[1]+[1+x for x in extra]
                for alts in parts(rest,2):
                    nlay+=1
                    res=solve(k,m,runs,alts)
                    if res: found=(runs,alts,res); break
                if found: break
            if found: break
        print("kap=%d k=%d m=%d layouts tried=%d -> %s  (%.0fs)"%(kap,k,m,nlay,"SAT" if found else "UNSAT",time.time()-t0),flush=True)
        if found:
            runs,alts,(adj,R,Y,alt)=found
            print("   runs",runs,"alternating cycle sizes",alts); print("   C1 K-runs",R,"C1 I-vertices",Y,"alt",alt)
            for u,a in enumerate(adj): print("   K",u,"-> I",a)
            sys.exit()
