# Theorem M*, "single low vertex" LP.  Fix a low vertex z with d = d(z) components (the set M_z).
# Saturated rows are split into W_z (share a component with z; n rows) and V_z (do not; v = r - n rows).
# Columns typed (inM, aW, aV, b, t): inM = 1 iff the component lies in M_z; then aV = 0 and t >= 1.
# Facts used:
#   - every component has >= 2 saturated attachments and >= kappa attachments in all;
#   - u in W_z has at least omega_z = (kappa+1+d-D(d))/2 components in M_z (D(d) = largest integer <= kappa of the parity of kappa+1+d);
#   - if V_z is non-empty, u in W_z and v in V_z differ in >= 2|C(u) & M_z| places, so |C(u) & M_z| <= floor(D1/2);
#   - Plotkin within W_z, within V_z, within U_kappa and across (bounds D1, D1, D1, D1 for W-V, D2 with U_kappa).
import sys, numpy as np
from scipy.optimize import linprog
def feas(kap,r,q,p,Dl,d,n):
    v=r-n; D1 = kap if kap%2==0 else kap-1; D2 = kap if kap%2==1 else kap-1
    Dd = kap if (d+1)%2==0 else kap-1; om=(kap+1+d-Dd)//2
    cols=[]
    for inM in (0,1):
        for t in range(1 if inM else 0,p+1):
            for aW in range(n+1):
                for aV in range((0 if inM else v)+1):
                    if aW+aV<2: continue
                    for b in range(q+1):
                        if aW+aV+b+t>=kap: cols.append((inM,aW,aV,b,t))
    if not cols: return False
    A=[];B=[]
    def le(f,rhs): A.append([f(*c) for c in cols]); B.append(rhs)
    le(lambda i,aW,aV,b,t:-1.0*i*aW, -om*n)
    if v>=1: le(lambda i,aW,aV,b,t:1.0*i*aW, (D1//2)*n)
    if n>1: le(lambda i,aW,aV,b,t:2*aW*(n-aW), D1*n*(n-1))
    if v>1: le(lambda i,aW,aV,b,t:2*aV*(v-aV), D1*v*(v-1))
    if q>1: le(lambda i,aW,aV,b,t:2*b*(q-b), D1*q*(q-1))
    if n and v: le(lambda i,aW,aV,b,t:aW*(v-aV)+(n-aW)*aV, D1*n*v)
    if n and q: le(lambda i,aW,aV,b,t:aW*(q-b)+(n-aW)*b, D2*n*q)
    if v and q: le(lambda i,aW,aV,b,t:aV*(q-b)+(v-aV)*b, D2*v*q)
    Ae=[[1.0]*len(cols),[c[0] for c in cols],[c[1] for c in cols],[c[2] for c in cols],[c[3] for c in cols],[c[4] for c in cols]]
    be=[r+q+p+1, d, n*(kap+1), v*(kap+1), q*kap, p*kap-Dl]
    res=linprog(c=[0]*len(cols),A_ub=np.array(A,float),b_ub=np.array(B,float),A_eq=np.array(Ae,float),b_eq=be,bounds=[(0,None)]*len(cols),method='highs')
    return res.status==0
if __name__=="__main__":
    kap=int(sys.argv[1]); r,q,p,Dl=[int(x) for x in sys.argv[2].split(',')]
    dmin=max(3,kap-Dl+p-1)
    for d in range(dmin,kap):
        ok=[n for n in range(2,r+1) if feas(kap,r,q,p,Dl,d,n)]
        print("kappa=%d %s d(z)=%d: feasible n (touchers of z):"%(kap,(r,q,p,Dl),d),ok,flush=True)
