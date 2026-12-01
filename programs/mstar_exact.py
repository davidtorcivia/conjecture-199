# Exact rational Farkas certificates for the Theorem M* LPs (mstar.py basic LP, mstar3.py sharper LP).
# System {A x <= b, Ae x = be, x >= 0}.  Certificate: y >= 0, w with  y^T A + w^T Ae >= 0 columnwise  and  y^T b + w^T be < 0.
# The first equality row of both LPs is the all-ones row (number of components), which is used to repair rounding errors exactly.
import sys, numpy as np, scipy.optimize as so
from fractions import Fraction as Fr
STATS={'certified':0,'feasible':0,'failed':0}
def xl(c=None,A_ub=None,b_ub=None,A_eq=None,b_eq=None,bounds=None,method=None):
    A=np.array(A_ub,float); b=np.array(b_ub,float); Ae=np.array(A_eq,float); be=np.array(b_eq,float); n=A.shape[1]
    for M_ in (A,b,Ae,be): assert np.all(np.abs(M_-np.round(M_))<1e-9)
    assert np.all(Ae[0]==1)
    class R: pass
    r=R()
    plain=so.linprog(c=[0]*n,A_ub=A,b_ub=b,A_eq=Ae,b_eq=be,bounds=[(0,None)]*n,method='highs')
    if plain.status==0:
        STATS['feasible']+=1; r.status=0; r.x=plain.x; return r
    mA=A.shape[0]; mE=Ae.shape[0]
    d=so.linprog(c=list(b)+list(be),A_ub=-np.hstack([A.T,Ae.T]),b_ub=np.zeros(n),bounds=[(0,1)]*mA+[(-1,1)]*mE,method='highs')
    Ai=[[int(round(v)) for v in row] for row in A]; bi=[int(round(v)) for v in b]
    Aei=[[int(round(v)) for v in row] for row in Ae]; bei=[int(round(v)) for v in be]
    good=False
    if d.status==0:
        for den in (10**9,10**7,10**12,10**5):
            y=[Fr(max(0.0,v)).limit_denominator(den) for v in d.x[:mA]]; w=[Fr(v).limit_denominator(den) for v in d.x[mA:]]
            red=[sum(y[i]*Ai[i][j] for i in range(mA) if y[i])+sum(w[i]*Aei[i][j] for i in range(mE) if w[i]) for j in range(n)]
            mn=min(red)
            if mn<0: w[0]-=mn                       # all-ones row: raises every reduced cost by -mn
            red=[sum(y[i]*Ai[i][j] for i in range(mA) if y[i])+sum(w[i]*Aei[i][j] for i in range(mE) if w[i]) for j in range(n)]
            val=sum(y[i]*bi[i] for i in range(mA))+sum(w[i]*bei[i] for i in range(mE))
            if all(v>=0 for v in red) and all(v>=0 for v in y) and val<0: good=True; break
    if good: STATS['certified']+=1; r.status=2
    else: STATS['failed']+=1; r.status=4
    return r
if __name__=="__main__":
    import mstar, mstar3
    mstar.linprog=xl; mstar3.linprog=xl
    for kap in [int(x) for x in sys.argv[1:]]:
        for key in STATS: STATS[key]=0
        ntup=0; bad=[]
        for p in range(2,kap-2):
            for Dl in range(p,kap-2):
                for r in range(kap+Dl,2*kap-1):
                    for q in range(0,2*kap-1-r):
                        if q+Dl>kap-2 or r+q+p<2*kap+1: continue
                        ntup+=1
                        f00=STATS['failed']
                        if not mstar.feas(kap,r,q,p,Dl)[0]:
                            if STATS['failed']>f00: bad.append((r,q,p,Dl,'basic certificate failed'))   # never treat a failed certificate as an exclusion
                            continue
                        dead=False
                        for theta in range(2,p+1):
                            f0=STATS['failed']
                            if not any(mstar3.feas(kap,r,q,p,Dl,theta,rH,rL) for rH in range(0,r+1) for rL in range(0,r-rH+1)) and STATS['failed']==f0:
                                dead=True; break
                        if not dead: bad.append((r,q,p,Dl))
        print("kappa=%d: tuples %d; LPs certified infeasible %d, LP-feasible %d, certificate failed %d; tuples NOT excluded: %s"%(kap,ntup,STATS['certified'],STATS['feasible'],STATS['failed'],bad),flush=True)
