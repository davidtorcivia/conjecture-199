# Exact rational Farkas certificates for the infeasibility of the histogram LPs (kappa = 6 closure of Theorem 2).
# For {A x <= b, Aeq x = beq, x >= 0}: a certificate is y >= 0, w with  y^T A + w^T Aeq >= 0 (every column)  and  y^T b + w^T beq < 0.
# Floating-point duals of an elastic LP are rounded to rationals, repaired exactly using the column-count equalities, and verified with Fractions.
import sys, importlib, math
from fractions import Fraction as Fr
import numpy as np
import scipy.optimize as so
# exactcert2.py = exactcert.py with a more general choice of the repair rows (see below); the verification of a certificate is unchanged.
STATS={'certified':0,'feasible':0,'failed':0,'worst':None}
def exact_linprog(c=None,A_ub=None,b_ub=None,A_eq=None,b_eq=None,bounds=None,method=None):
    A=np.array(A_ub,dtype=float); b=np.array(b_ub,dtype=float); Ae=np.array(A_eq,dtype=float); be=np.array(b_eq,dtype=float)
    n=A.shape[1]
    for M_ in (A,b,Ae,be):
        # all data must be EXACT integers (exact test; the earlier tolerance 1e-9 could in principle certify a rounded programme)
        if not all(Fr(float(v)).denominator==1 for v in np.asarray(M_).ravel()): raise ValueError("non-integer LP data")
    if c is not None and any(v!=0 for v in c): raise ValueError("exact_linprog certifies feasibility problems only (c = 0)")
    if bounds is not None and any(tuple(bd)!=(0,None) for bd in bounds): raise ValueError("exact_linprog assumes x >= 0 with no upper bounds")
    class R: pass
    r=R()
    plain=so.linprog(c=[0]*n,A_ub=A,b_ub=b,A_eq=Ae,b_eq=be,bounds=[(0,None)]*n,method='highs')
    if plain.status==0:
        STATS['feasible']+=1; r.status=0; r.x=plain.x; return r
    A2=np.hstack([A,-np.ones((A.shape[0],1))]); Ae2=np.hstack([Ae,np.zeros((Ae.shape[0],1))])
    el=so.linprog(c=[0]*n+[1],A_ub=A2,b_ub=b,A_eq=Ae2,b_eq=be,bounds=[(0,None)]*(n+1),method='highs')
    have_el=not (el.status!=0 or el.ineqlin is None or el.ineqlin.marginals is None)
    if not have_el:
        # the equalities alone are inconsistent with x >= 0; simplest exact certificate = an equality row with positive right-hand side and no admissible column
        triv=any(be[i]>0 and not np.any(Ae[i]!=0) for i in range(Ae.shape[0])) or any(be[i]<0 and np.all(Ae[i]>=0) for i in range(Ae.shape[0]))
        if triv: STATS['certified']+=1; r.status=2; return r
        # otherwise fall through to the direct Farkas dual below
    Ai=[[Fr(int(round(v))) for v in row] for row in A_ub]; bi=[Fr(int(round(v))) for v in b_ub]
    Aei=[[Fr(int(round(v))) for v in row] for row in A_eq]; bei=[Fr(int(round(v))) for v in b_eq]
    assert all(abs(float(Ai[i][j])-A[i][j])<1e-9 for i in range(len(Ai)) for j in range(n))      # all data are integers
    cand_rows=[i for i in range(len(Aei)) if all(v in (0,1) for v in Aei[i])]
    # exactcert2: choose, greedily, 0/1 equality rows with pairwise disjoint supports that together cover every column exactly once
    # (in exactcert.py all 0/1 equality rows had to do so; the last-stage programmes have one extra, overlapping, 0/1 row).
    count_rows=[]; covered=[0]*n
    for i in cand_rows:
        if all(not (Aei[i][j] and covered[j]) for j in range(n)):
            count_rows.append(i)
            for j in range(n):
                if Aei[i][j]: covered[j]=1
    cover=[sum(Aei[i][j] for i in count_rows) for j in range(n)]
    ok=all(cv==1 for cv in cover)
    def attempt(yf,wf,den):
        # round floating multipliers, repair exactly with the column-count equalities, verify with Fractions
        y=[Fr(max(0.0,v)).limit_denominator(den) for v in yf]; w=[Fr(v).limit_denominator(den) for v in wf]
        red=[sum(y[i]*Ai[i][j] for i in range(len(Ai)) if y[i])+sum(w[i]*Aei[i][j] for i in range(len(Aei)) if w[i]) for j in range(n)]
        if ok:
            for i in count_rows:
                mn=min((red[j] for j in range(n) if Aei[i][j]==1),default=Fr(0))
                if mn<0: w[i]-=mn
            red=[sum(y[i]*Ai[i][j] for i in range(len(Ai)) if y[i])+sum(w[i]*Aei[i][j] for i in range(len(Aei)) if w[i]) for j in range(n)]
        val=sum(y[i]*bi[i] for i in range(len(bi)))+sum(w[i]*bei[i] for i in range(len(bei)))
        return (ok and all(v>=0 for v in red) and all(v>=0 for v in y) and val<0), val
    good=False; val=None
    for den in ((10**6,10**4,10**8,10**3,10**10) if have_el else ()):
        good,val=attempt([-v for v in el.ineqlin.marginals],[-v for v in el.eqlin.marginals],den)
        if good: break
    if not good:
        # second route: solve the Farkas dual directly, normalised, for the most negative value:
        # min y.b + w.be  s.t.  y^T A + w^T Aeq >= 0,  0 <= y <= 1,  -1 <= w <= 1
        mA=A.shape[0]; mE=Ae.shape[0]
        d=so.linprog(c=list(b)+list(be),A_ub=-np.hstack([A.T,Ae.T]),b_ub=np.zeros(n),bounds=[(0,1)]*mA+[(-1,1)]*mE,method='highs')
        if d.status==0:
            for den in (10**6,10**4,10**8,10**3,10**10):
                good,val=attempt(list(d.x[:mA]),list(d.x[mA:]),den)
                if good: break
    if good:
        STATS['certified']+=1
        if STATS['worst'] is None or val>STATS['worst']: STATS['worst']=val
        r.status=2
    else:
        STATS['failed']+=1; r.status=4
    return r
def run(modname,kap,pairs):
    mod=importlib.import_module(modname); mod.linprog=exact_linprog
    bad=[]
    for k,m in pairs:
        for q in range(2,m):
            for t in range(1,m):
                f=mod.feasible(kap,k,m,q,t)
                if f: bad.append((k,m,q,t))
    return bad
if __name__=="__main__":
    kap=6; pairs=[(13,10),(13,11),(13,12),(14,11),(14,12),(15,11),(15,12)]
    for modname in ('hist4c','hist4z'):
        for key in STATS: STATS[key]=0 if key!='worst' else None
        bad=run(modname,kap,pairs)
        print("%s: profiles with exact certificate %d, LP-feasible %d, certificate failed %d; largest (least negative) certificate value %s"%(modname,STATS['certified'],STATS['feasible'],STATS['failed'],STATS['worst']),flush=True)
    # the 2-block LP on the rest of the triangle
    import histlp; histlp.linprog=exact_linprog
    for key in STATS: STATS[key]=0 if key!='worst' else None
    alive=[]
    for k in range(13,20):
        for m in range(7,k):
            if 2*k>3*m-3: continue
            for r in range(kap,m):
                f=histlp.run(kap,k,m,r)
                if f: alive.append((k,m,r))
    print("histlp (2-block), kappa=6 triangle: certified %d, LP-feasible %d (pairs: %s), failed %d"%(STATS['certified'],STATS['feasible'],sorted(set((k,m) for k,m,r in alive)),STATS['failed']))
