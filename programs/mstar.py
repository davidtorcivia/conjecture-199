# Theorem M* for all kappa: is a minimum critical cutset S (c(G-S) = |S|+1) with |S| >= 2 kappa consistent with Theorem W's facts?
# Rows: S_sat (r rows, weight kappa+1), U_kappa (q rows, weight kappa), S_low (p rows, weights 3..kappa-1, total p*kappa - Delta).
# Columns = components (r+q+p+1 of them), typed (a, b, t) = numbers of attachments in the three row classes; a + b + t >= kappa, a >= 2.
import sys, numpy as np, itertools
from scipy.optimize import linprog
def feas(kap,r,q,p,Dl,extra=True):
    Dss = kap if kap%2==0 else kap-1          # two (kappa+1)-sets, or two kappa-sets: even symmetric difference <= kappa
    Dsu = kap if kap%2==1 else kap-1          # sizes kappa+1 and kappa: odd symmetric difference <= kappa
    cols=[(a,b,t) for a in range(2,r+1) for b in range(q+1) for t in range(p+1) if a+b+t>=kap]
    A=[];B=[]
    def le(f,rhs): A.append([f(*c) for c in cols]); B.append(rhs)
    le(lambda a,b,t:2*a*(r-a), Dss*r*(r-1))
    if q>1: le(lambda a,b,t:2*b*(q-b), Dss*q*(q-1))
    if q>0: le(lambda a,b,t:a*(q-b)+(r-a)*b, Dsu*r*q)
    Ae=[[1.0]*len(cols),[c[0] for c in cols],[c[1] for c in cols],[c[2] for c in cols]]
    be=[r+q+p+1, r*(kap+1), q*kap, p*kap-Dl]
    res=linprog(c=[0]*len(cols),A_ub=np.array(A,float),b_ub=np.array(B,float),A_eq=np.array(Ae,float),b_eq=be,bounds=[(0,None)]*len(cols),method='highs')
    return res.status==0, (res.x if res.status==0 else None), cols
if __name__=="__main__":
    for kap in [int(x) for x in sys.argv[1:]]:
        alive=[]
        for p in range(2,kap-2):
            for Dl in range(p,kap-2):
                for r in range(kap+Dl,2*kap-1):
                    for q in range(0,2*kap-1-r):          # w = r+q <= 2kappa-2
                        if q+Dl>kap-2: continue
                        if r+q+p<2*kap: continue
                        ok,x,cols=feas(kap,r,q,p,Dl)
                        if ok: alive.append((r,q,p,Dl))
        print(kap,"tuples with s>=2kappa LP-feasible:",len(alive),alive[:12],flush=True)
