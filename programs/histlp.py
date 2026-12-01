# Histogram LP of Neon note 46 (2-block version): A = E+ (a = k-m+1), B = K \ E+ (b = m-1), R2 (size r), I_rest (m0 = m-r).
# Variables: nR[by] = number of y in R2 with d_B(y)=by;  nI[ax,bx] = number of x in I_rest with (d_A,d_B)=(ax,bx).
import sys, math
import numpy as np
from scipy.optimize import linprog
def run(kap,k,m,r,use=(1,2,3,4,5,6),want_dual=False):
    a=k-m+1; b=m-1; m0=m-r
    if m0<1 or r<kap: return None
    VR=[by for by in range(kap,b+1)]
    VI=[(ax,bx) for ax in range(0,a+1) for bx in range(0,b+1) if kap<=ax+bx<=m-1]
    n=len(VR)+len(VI); A_ub=[]; b_ub=[]
    def row(fR,fI): return [fR(by) for by in VR]+[fI(ax,bx) for ax,bx in VI]
    if 1 in use: A_ub.append(row(lambda by:by, lambda ax,bx:bx)); b_ub.append(b*(kap+1))
    if 2 in use: A_ub.append(row(lambda by:0, lambda ax,bx:ax)); b_ub.append(a*min(kap+1,2*kap+1-2*math.ceil(kap*r/b)))
    if 3 in use: A_ub.append(row(lambda by:by, lambda ax,bx:0)); b_ub.append(kap*b)
    if 4 in use: A_ub.append(row(lambda by:a*by, lambda ax,bx:ax*(b-bx)+(a-ax)*bx)); b_ub.append(kap*a*b)
    if 5 in use: A_ub.append(row(lambda by:2*by*(b-by), lambda ax,bx:2*bx*(b-bx))); b_ub.append(kap*b*(b-1))
    if 6 in use: A_ub.append(row(lambda by:0, lambda ax,bx:2*ax*(a-ax))); b_ub.append(kap*a*(a-1))
    A_eq=[row(lambda by:1, lambda ax,bx:0), row(lambda by:0, lambda ax,bx:1)]; b_eq=[r,m0]
    res=linprog(c=[0]*n,A_ub=np.array(A_ub,dtype=float),b_ub=np.array(b_ub,dtype=float),A_eq=np.array(A_eq,dtype=float),b_eq=np.array(b_eq,dtype=float),bounds=[(0,None)]*n,method='highs')
    return res.status==0
if __name__=="__main__":
    kap=int(sys.argv[1]); surv=[]
    for k in range(2*kap+1,4*kap-4):
        for m in range(kap+1,k):
            if 2*k>3*m-3: continue                       # outside the open triangle (Neon's lower edge)
            rs=[r for r in range(kap,m) if run(kap,k,m,r)]
            if rs: surv.append((k,m,rs))
    print("kappa=%d: surviving (k,m) pairs in the open triangle: %d"%(kap,len(surv)))
    for s in surv: print("  k=%d m=%d feasible r: %s"%s)
