# mstar.py + split of S_sat into S1 (shares a component with some low vertex; r1 rows) and S0 (r0 = r - r1 rows).
# Columns typed (a1, a0, b, t).  If t >= 1 then a0 = 0.  Every component has >= 2 saturated attachments.
# A row of S1 shares >= omega components with some low vertex z, omega = ceil((d_z + 1)/2) >= ceil((dmin+1)/2), dmin = max(3, kappa - Delta + p - 1).
# Linear form used: sum over columns with t >= 1 of a1  >=  r1 * omega.
import sys, numpy as np
from scipy.optimize import linprog
def feas(kap,r,q,p,Dl,r1):
    r0=r-r1; Dss = kap if kap%2==0 else kap-1; Dsu = kap if kap%2==1 else kap-1
    dmin=max(3,kap-Dl+p-1); om=(dmin+2)//2
    cols=[]
    for a1 in range(r1+1):
        for a0 in range(r0+1):
            if a1+a0<2: continue
            for b in range(q+1):
                for t in range(p+1):
                    if t>=1 and a0>0: continue
                    if a1+a0+b+t>=kap: cols.append((a1,a0,b,t))
    if not cols: return False
    A=[];B=[]
    def le(f,rhs): A.append([f(*c) for c in cols]); B.append(rhs)
    sz=[r1,r0,q]; D=[[Dss,Dss,Dsu],[Dss,Dss,Dsu],[Dsu,Dsu,Dss]]
    for i in range(3):
        if sz[i]>1: le(lambda *c,i=i:2*c[i]*(sz[i]-c[i]), D[i][i]*sz[i]*(sz[i]-1))
        for j in range(i+1,3):
            if sz[i] and sz[j]: le(lambda *c,i=i,j=j:c[i]*(sz[j]-c[j])+(sz[i]-c[i])*c[j], D[i][j]*sz[i]*sz[j])
    le(lambda a1,a0,b,t:-1.0*a1*(t>=1), -r1*om)
    Ae=[[1.0]*len(cols),[c[0] for c in cols],[c[1] for c in cols],[c[2] for c in cols],[c[3] for c in cols]]
    be=[r+q+p+1, r1*(kap+1), r0*(kap+1), q*kap, p*kap-Dl]
    res=linprog(c=[0]*len(cols),A_ub=np.array(A,float),b_ub=np.array(B,float),A_eq=np.array(Ae,float),b_eq=be,bounds=[(0,None)]*len(cols),method='highs')
    return res.status==0
if __name__=="__main__":
    import mstar
    for kap in [int(x) for x in sys.argv[1:]]:
        alive=[]; n1=0
        for p in range(2,kap-2):
            for Dl in range(p,kap-2):
                for r in range(kap+Dl,2*kap-1):
                    for q in range(0,2*kap-1-r):
                        if q+Dl>kap-2 or r+q+p<2*kap: continue
                        if not mstar.feas(kap,r,q,p,Dl)[0]: continue
                        n1+=1
                        ok=[r1 for r1 in range(2,r+1) if feas(kap,r,q,p,Dl,r1)]
                        if ok: alive.append((r,q,p,Dl,ok))
        print(kap,"survive basic:",n1,"survive with S1/S0 split:",len(alive),alive[:8],flush=True)
