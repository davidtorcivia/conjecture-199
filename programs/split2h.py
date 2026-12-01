# Split-graph minimum-2-factor structure test, v2: rules of Neon notes 35-37.
# RULES env: subset of letters  B (Part 2 basics), P (addendum), 1 (N1: z in T*), 2 (N2), 3 (N3), 5 (N5), D (degree cap, Part 3), Z (z on an alternating cycle allowed + its rule)
import sys, itertools, time, os
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
kap=int(sys.argv[1]); kmin=int(sys.argv[2]); kmax=int(sys.argv[3]); RULES=os.environ.get('RULES','BP1235DZ'); ABL=os.environ.get('ABL','')
def parts(total,minp):
    def rec(rem,mx):
        if rem==0: yield []; return
        for p in range(min(rem,mx),minp-1,-1):
            for rest in rec(rem-p,p): yield [p]+rest
    return rec(total,total)
def comps(total,nparts):
    if nparts==1: yield [total]; return
    for a in range(total+1):
        for rest in comps(total-a,nparts-1): yield [a]+rest
def solve(k,m,runs,alts,zpos):
    # runs: K+-run lengths on C1; zpos = 'C1' (then runs[0]==1 is z) or index j of the alternating cycle containing z
    Kn=0; In=0; seq=[]            # C1 as cyclic sequence of ('K',id|'z') / ('I',id)
    for i,l in enumerate(runs):
        if zpos=='C1' and i==0: seq.append(('K','z'))
        else:
            for _ in range(l): seq.append(('K',Kn)); Kn+=1
        seq.append(('I',In)); In+=1
    alt=[]
    for j,q in enumerate(alts):
        cs=[]
        for t in range(q):
            if zpos==j and t==0: cs.append('z')
            else: cs.append(Kn); Kn+=1
        xs=list(range(In,In+q)); In+=q; alt.append((cs,xs))
    if Kn!=k or In!=m: return None
    top=[0]; A={}
    for u in range(k):
        for x in range(m): top[0]+=1; A[(u,x)]=top[0]
    s=Cadical153()
    def L(u,x): return True if u=='z' else A[(u,x)]
    def clause(lits):       # lits: list of (sign, literal-or-True) meaning sign*lit ; True constants handled
        out=[]
        for sg,l in lits:
            if l is True:
                if sg>0: return
                continue
            out.append(sg*l)
        s.add_clause(out)
    def card(kind,lits,b):
        c=getattr(CardEnc,kind)(lits=lits,bound=b,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],c.nv)
        for cl in c.clauses: s.add_clause(cl)
    nI1=len(runs)
    for x in range(m):
        if not (('a' in ABL and x<nI1) or ('b' in ABL and x>=nI1)): card('atleast',[A[(u,x)] for u in range(k)],kap)
        if 'D' in RULES: card('atmost',[A[(u,x)] for u in range(k)],(k+m)//2-1)
    if 'c' not in ABL:
        for u in range(k): card('atmost',[A[(u,x)] for x in range(m)],kap+1)
    for u,v in (itertools.combinations(range(k),2) if 'd' not in ABL else []):
        xs=[]
        for x in range(m):
            top[0]+=1; d=top[0]; xs.append(d); a,b=A[(u,x)],A[(v,x)]
            s.add_clause([-a,b,d]); s.add_clause([a,-b,d])
        card('atmost',xs,kap)
    n1=len(seq)
    for i,(t,v) in enumerate(seq):
        if t=='I':
            for j in (i-1,(i+1)%n1): clause([(1,L(seq[j][1],v))])
    for cs,xs in alt:
        q=len(cs)
        for t in range(q): clause([(1,L(cs[t],xs[t]))]); clause([(1,L(cs[(t+1)%q],xs[t]))])
    Ialt=[x for cs,xs in alt for x in xs]
    isK=[t=='K' for t,_ in seq]
    cedges=[i for i in range(n1) if isK[i] and isK[(i+1)%n1]]          # clique edge from position i to i+1
    Em=[seq[i][1] for i in cedges]; Ep=[seq[(i+1)%n1][1] for i in cedges]
    if 'z' in Em+Ep: return None
    if 'B' in RULES:
        for x in Ialt:
            for u in set(Em+Ep): clause([(-1,L(u,x))])
    # T* indicators for K+ vertices of C1 with both neighbours in I
    Tv={}
    for i in range(n1):
        if isK[i] and not isK[i-1] and not isK[(i+1)%n1]:
            v=seq[i][1]
            if v=='z': Tv[i]=True if '1' in RULES else None
            else:
                top[0]+=1; T=top[0]; Tv[i]=T
                for x in Ialt: s.add_clause([-A[(v,x)],T])
                s.add_clause([-T]+[A[(v,x)] for x in Ialt])
    if 'B' in RULES:
        cand=[T for i,T in Tv.items() if T is not True and T is not None]
        if not cand: return None
        s.add_clause(cand)
    def nextedge(i,sq,ce):   # first clique edge start position clockwise after position i in sequence sq
        nn=len(sq)
        for d in range(1,nn+1):
            if (i+d)%nn in ce: return (i+d)%nn
    def prevedge(i,sq,ce):   # last clique edge (start position) before position i
        nn=len(sq)
        for d in range(1,nn+1):
            if (i-d-0)%nn in ce and True:
                j=(i-d)%nn
                if j in ce: return j
    ce=set(cedges)
    for i,T in Tv.items():
        if T is None: continue
        vp=seq[(i+1)%n1][1]; vm=seq[i-1][1]; Tl=(-1,T)
        if 'B' in RULES:
            for b in Ep: clause([Tl,(-1,L(b,vp))])
            for a in Em: clause([Tl,(-1,L(a,vm))])
        if 'P' in RULES:
            an=nextedge(i,seq,ce); bp=prevedge(i,seq,ce)
            for j in cedges:
                if j!=an: clause([Tl,(-1,L(seq[j][1],vp))])
                if j!=bp: clause([Tl,(-1,L(seq[(j+1)%n1][1],vm))])
        v=seq[i][1]
        if '2' in RULES or '5' in RULES:
            for cs,xs in alt:
                q=len(cs)
                for t in range(q):
                    y=xs[t]; ym=cs[t]; yp=cs[(t+1)%q]; Vy=(-1,L(v,y))
                    if '2' in RULES:
                        for x in (vm,vp):
                            for u in (ym,yp): clause([Vy,(-1,L(u,x))])
                    if '5' in RULES:
                        for t2 in range(q):
                            y2=xs[t2]
                            if t2!=t and t2!=(t-1)%q:          # y' != y, y' != y^{--}
                                for x in (vm,vp): clause([Vy,(-1,L(ym,y2)),(-1,L(cs[t2],x))])        # (y')^- = cs[t2]
                            if t2!=t and t2!=(t+1)%q:          # y' != y, y' != y^{++}
                                for x in (vm,vp): clause([Vy,(-1,L(yp,y2)),(-1,L(cs[(t2+1)%q],x))])  # (y')^+ = cs[t2+1]
    if '3' in RULES:
        for wi in range(n1):
            if not(isK[wi] and isK[wi-1] and isK[(wi+1)%n1]): continue
            w=seq[wi][1]
            sq=[seq[j] for j in range(n1) if j!=wi]; nn=len(sq)
            ce2=set(j for j in range(nn) if sq[j][0]=='K' and sq[(j+1)%nn][0]=='K')
            pos={sq[j]:j for j in range(nn)}
            for xi in range(nn):
                if sq[xi][0]!='I': continue
                x=sq[xi][1]; xm=sq[xi-1][1]; xp=sq[(xi+1)%nn][1]; Wx=(-1,L(w,x))
                for i,T in Tv.items():
                    if T is None: continue
                    vi=pos[seq[i]]; vp=sq[(vi+1)%nn][1]; vm=sq[vi-1][1]; Tl=(-1,T)
                    if seq[i][1] in (xm,xp): continue
                    clause([Wx,Tl,(-1,L(xm,vm))])
                    clause([Wx,Tl,(-1,L(xp,vp))])
                    # clockwise from v to x^- : is there a clique edge of C1-w strictly between?
                    j=vi; sep=False
                    while j!=(xi-1)%nn:
                        if j in ce2: sep=True
                        j=(j+1)%nn
                    if sep: clause([Wx,Tl,(-1,L(xm,vp))])
                    j=(xi+1)%nn; sep=False
                    while j!=vi:
                        if j in ce2: sep=True
                        j=(j+1)%nn
                    if sep: clause([Wx,Tl,(-1,L(xp,vm))])
    if zpos!='C1':
        cs,xs=alt[zpos]; q=len(cs); zm=xs[q-1]; zp=xs[0]     # I-neighbours of z on its cycle (cs[0] = z)
        for w in range(k):
            if w in cs or w in Em or w in Ep: continue
            s.add_clause([-A[(w,zm)]]); s.add_clause([-A[(w,zp)]])
    if s.solve():
        mdl=set(l for l in s.get_model() if l>0)
        return [[x for x in range(m) if A[(u,x)] in mdl] for u in range(k)],seq,alt
    return None
t0=time.time()
for k in range(kmin,kmax+1):
    for m in range(max(4,kap),k):
        e=k+1-m; nlay=0; found=None
        for p in range(2,m-1):
            rest=m-p
            for alts in parts(rest,2):
                zopts=['C1']+([j for j in range(len(alts)) if j==0 or alts[j]!=alts[j-1]] if 'Z' in RULES else [])
                for zpos in zopts:
                    if zpos=='C1':
                        gen=([1]+[1+x for x in extra] for extra in comps(e,p-1))
                    else:
                        gen=([1+x for x in extra] for extra in comps(e,p))
                    for runs in gen:
                        nlay+=1
                        res=solve(k,m,runs,alts,zpos)
                        if res: found=(runs,alts,zpos,res); break
                    if found: break
                if found: break
            if found: break
        print("kap=%d k=%d m=%d layouts=%d -> %s  (%.0fs)"%(kap,k,m,nlay,"SAT" if found else "UNSAT",time.time()-t0),flush=True)
        if found:
            runs,alts,zpos,(adj,seq,alt)=found
            print("   runs",runs,"alt sizes",alts,"z on",zpos); print("   C1:"," ".join("%s%s"%(t,v) for t,v in seq)); print("   alt cycles:",alt)
            for u,a in enumerate(adj): print("   K",u,"-> I",a)
            if not os.environ.get('CONT'): sys.exit()
