# Closure-partition LP (path version), no 2-factor structure.  From the proof of Theorem D:
#   K = K_hi (r rows, kappa <= r <= tau) + K_lo (s = k - r rows, each of weight <= m-1-tau, containing u*),
#   I = I_lo (tau+1 columns, each of degree <= tau, containing x*) + I_hi (m-tau-1 columns).
#   u* has no neighbour in I_lo; x* has no neighbour in K_lo; anticode with u*: every row has <= kappa neighbours in I_lo.
import sys, numpy as np
from scipy.optimize import linprog
def feas(kap,k,m,tau,r,extra=True):
    s=k-r; nlo=tau+1; nhi=m-tau-1; M=min(m-1-tau,kap+1)
    cols=[]
    for cl,cap in (('lo',tau),('hi',min(m-1,k))):
        for a in range(r+1):
            for b in range(s+1):
                if kap<=a+b<=cap: cols.append((cl,a,b))
    A=[];B=[]
    def le(f,rhs): A.append([f(c,a,b) for c,a,b in cols]); B.append(rhs)
    le(lambda c,a,b:a, r*(kap+1)); le(lambda c,a,b:b, s*M)
    le(lambda c,a,b:b*(c=='lo'), (s-1)*min(kap,M))                 # u* in K_lo sees nothing in I_lo
    le(lambda c,a,b:a*(c=='lo'), r*kap)                            # anticode with u*
    le(lambda c,a,b:-1.0*(c=='lo' and b==0), -1)                   # x*
    le(lambda c,a,b:2*a*(r-a), kap*r*(r-1)); le(lambda c,a,b:2*b*(s-b), kap*s*(s-1)); le(lambda c,a,b:a*(s-b)+(r-a)*b, kap*r*s)
    if extra:
        le(lambda c,a,b:1.0*(b==0), r-1)                           # strict Hall on K_hi
        le(lambda c,a,b:-1.0*a*(a+b==kap), -r); le(lambda c,a,b:-1.0*b*(a+b==kap), -s)   # every clique vertex has a neighbour of degree kappa
    Ae=[[1.0*(c=='lo') for c,a,b in cols],[1.0*(c=='hi') for c,a,b in cols]]
    res=linprog(c=[0]*len(cols),A_ub=np.array(A,float),b_ub=np.array(B,float),A_eq=np.array(Ae),b_eq=[nlo,nhi],bounds=[(0,None)]*len(cols),method='highs')
    return res.status==0
if __name__=="__main__":
    for kap in range(4,13):
        alive=[]; tot=0
        for k in range(2*kap+1,4*kap-4):
            for m in range(kap+1,k):
                if 2*k>3*m-3: continue
                tot+=1
                ok=[(tau,r) for tau in range(kap,m-1) for r in range(kap,tau+1) if feas(kap,k,m,tau,r)]
                if ok: alive.append((k,m,len(ok)))
        print(kap,"triangle pairs",tot,"alive",len(alive),alive[:10],flush=True)
