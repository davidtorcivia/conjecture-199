# Block-count LP for the split-graph case (z on C1).  K-blocks: Ka (alt), T (=T*), Kr (rest), E (=E+ heads of clique edges).
# I-blocks: Ia (alt), Tp (=(T*)+), Ir (rest of I1).  Variables: edge counts x[P][Q].  All constraints below are proved valid in note 46 / Neon note 45.
import sys, itertools
import numpy as np
from scipy.optimize import linprog
def feasible(kap,k,m,q,t,verbose=False):
    e=k-m+1; rho=k-q-t-e; ir=m-q-t
    if rho<0 or ir<1 or q<2 or t<1 or q+t<kap: return None
    KB={'Ka':q,'T':t,'Kr':rho,'E':e}; IB={'Ia':q,'Tp':t,'Ir':ir}
    var={}; 
    for P in KB:
        for Q in IB: var[(P,Q)]=len(var)
    n=len(var); A=[]; b=[]; bounds=[]
    for (P,Q),i in var.items():
        ub=KB[P]*IB[Q]
        if (P,Q) in (('E','Ia'),('E','Tp'),('Kr','Ia')): ub=0
        bounds.append((0,ub))
    def le(coef,rhs):
        row=[0.0]*n
        for key,c in coef.items(): row[var[key]]+=c
        A.append(row); b.append(rhs)
    for Q in IB: le({(P,Q):-1 for P in KB}, -kap*IB[Q])                 # every I-vertex has >= kap K-neighbours
    for P in KB: le({(P,Q):1 for Q in IB}, (kap+1)*KB[P])                # every K-vertex has <= kap+1 I-neighbours
    for P in ('Ka','T','Kr'): le({(P,'Ia'):1,(P,'Tp'):1}, kap*KB[P])     # <= kap neighbours inside R2 (compare with a vertex of E)
    le({('T','Tp'):-1}, -t)                                              # v ~ v+
    le({('T','Ia'):-1}, -t)                                              # definition of T*
    le({('Ka','Ia'):-1}, -2*q)                                           # cycle edges of the alternating cycles
    le({('E','Ir'):-1}, -e)                                              # vertex-minimality: every K-vertex has an I-neighbour
    le({('Ka','Tp'):1,('T','Ia'):1}, t*q)                                # N2 (anti-diagonal bound)
    for P in ('Ka','T','Kr'):                                            # sum over u in P, w in E of Delta(u,w) <= kap|P||E|
        if KB[P]==0: continue
        le({(P,'Ia'):e,(P,'Tp'):e,(P,'Ir'):e,('E','Ir'):-KB[P]}, kap*KB[P]*e)
        le({(P,'Ia'):e,(P,'Tp'):e,(P,'Ir'):-e,('E','Ir'):KB[P]}, kap*KB[P]*e)
    res=linprog(c=[0]*n,A_ub=np.array(A),b_ub=np.array(b),bounds=bounds,method='highs')
    return res.status==0
if __name__=="__main__":
    kap=int(sys.argv[1]); kmax=int(sys.argv[2])
    for k in range(kap+1,kmax+1):
        for m in range(kap,k):
            surv=[(q,t) for q in range(2,m) for t in range(1,m) if feasible(kap,k,m,q,t)]
            tot=sum(1 for q in range(2,m) for t in range(1,m) if feasible(kap,k,m,q,t) is not None)
            print("kap=%d k=%d m=%d: (q,t) profiles %d, LP-feasible %d %s"%(kap,k,m,tot,len(surv),("e.g. "+str(surv[:6])) if surv else ""))
