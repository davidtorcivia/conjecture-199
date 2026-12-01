# Theorem M*, sharper LP.  Saturated rows are split into three classes according to g(u) = max number of low vertices on a component of u:
#   class 0: g = 0 (touches no low vertex), class L: 1 <= g < theta, class H: g >= theta.
# Valid facts used (G completed so that vertices sharing a component are adjacent):
#   - a saturated u and a low z that share a component share at least omega components, omega = min over admissible d_z of (kappa+1+d_z-Dmax)/2
#     with Dmax = kappa or kappa-1 according to parity;
#   - hence  sum over components C of u of t_C  >=  omega * (number of low vertices u touches)  >=  omega * g(u).
# Column types (aH, aL, a0, b, t).  t >= 1 forces a0 = 0; t >= theta forces aL = 0.
import sys, numpy as np
from scipy.optimize import linprog
def omega(kap,p,Dl):
    dmin=max(3,kap-Dl+p-1); best=None
    for d in range(dmin,kap):
        Dmax=kap if (kap+1+d-kap)%2==0 else kap-1
        v=(kap+1+d-Dmax)//2
        best=v if best is None else min(best,v)
    return best
def feas(kap,r,q,p,Dl,theta,rH,rL):
    r0=r-rH-rL; om=omega(kap,p,Dl)
    Dss = kap if kap%2==0 else kap-1; Dsu = kap if kap%2==1 else kap-1
    cols=[]
    for t in range(p+1):
        for aH in range(rH+1):
            for aL in range((rL if t<theta else 0)+1):
                for a0 in range((r0 if t==0 else 0)+1):
                    if aH+aL+a0<2: continue
                    for b in range(q+1):
                        if aH+aL+a0+b+t>=kap: cols.append((aH,aL,a0,b,t))
    if not cols: return False
    A=[];B=[]
    def le(f,rhs): A.append([f(*c) for c in cols]); B.append(rhs)
    sz=[rH,rL,r0,q]; D=[[Dss,Dss,Dss,Dsu]]*3+[[Dsu,Dsu,Dsu,Dss]]
    for i in range(4):
        if sz[i]>1: le(lambda *c,i=i:2*c[i]*(sz[i]-c[i]), D[i][i]*sz[i]*(sz[i]-1))
        for j in range(i+1,4):
            if sz[i] and sz[j]: le(lambda *c,i=i,j=j:c[i]*(sz[j]-c[j])+(sz[i]-c[i])*c[j], D[i][j]*sz[i]*sz[j])
    if rH: le(lambda aH,aL,a0,b,t:-1.0*aH*t, -om*theta*rH); le(lambda aH,aL,a0,b,t:-1.0*aH*(t>=theta), -rH)
    if rL: le(lambda aH,aL,a0,b,t:-1.0*aL*t, -om*rL);       le(lambda aH,aL,a0,b,t:-1.0*aL*(t>=1), -rL)
    Ae=[[1.0]*len(cols)]+[[c[i] for c in cols] for i in range(5)]
    be=[r+q+p+1, rH*(kap+1), rL*(kap+1), r0*(kap+1), q*kap, p*kap-Dl]
    res=linprog(c=[0]*len(cols),A_ub=np.array(A,float),b_ub=np.array(B,float),A_eq=np.array(Ae,float),b_eq=be,bounds=[(0,None)]*len(cols),method='highs')
    return res.status==0
def alive(kap,r,q,p,Dl):
    # a tuple is dead if for SOME theta no (rH, rL) is feasible
    out={}
    for theta in range(2,p+1):
        ok=[(rH,rL) for rH in range(0,r+1) for rL in range(0,r-rH+1) if feas(kap,r,q,p,Dl,theta,rH,rL)]
        if not ok: return None
        out[theta]=ok[:3]
    return out
if __name__=="__main__":
    kap=int(sys.argv[1])
    for t in sys.argv[2:]:
        r,q,p,Dl=[int(v) for v in t.split(',')]
        print(kap,(r,q,p,Dl),"omega",omega(kap,p,Dl),alive(kap,r,q,p,Dl),flush=True)
