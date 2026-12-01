# 4-block histogram LP for the split case (z on C1).  K-blocks: A=K_alt (q), T=T* (t), R=K_rest (rho), E=E+ (e).
# Column classes: I_alt (q columns; degrees (a,th), none in R,E), TP=(T*)+ (t columns; (a,b,th), none in E), I_rest (m-q-t columns; (a,b,th,h)).
# All constraints are ones proved by hand in notes 45-46 and my addenda.  Infeasible => that (kappa,k,m,q,t) profile is impossible.
import sys, itertools
import numpy as np
from scipy.optimize import linprog
def feasible(kap,k,m,q,t):
    # z on an alternating cycle: K_alt has q-1 vertices; Neon note 37 Lemma B gives q >= kappa+3 for z's cycle, so q >= kappa+3
    e=k-m+1; qa=q-1; rho=k-e-qa-t; nr=m-q-t
    if rho<0 or nr<1 or q<kap+3 or t<1 or qa+t<kap: return None
    size={'A':qa,'T':t,'R':rho,'E':e}
    cols=[]   # (class, dict of block degrees)
    for a in range(1,qa+1):
        for th in range(0,t+1):
            if kap<=a+th<=m-1: cols.append(('IA',{'A':a,'T':th,'R':0,'E':0}))
    for a in range(0,qa):
        for b in range(0,rho+1):
            for th in range(1,t+1):
                if kap<=a+b+th<=m-1: cols.append(('TP',{'A':a,'T':th,'R':b,'E':0}))
    for a in range(0,qa+1):
        for b in range(0,rho+1):
            for th in range(0,t+1):
                for h in range(0,e+1):
                    if kap<=a+b+th+h<=m-1: cols.append(('IR',{'A':a,'T':th,'R':b,'E':h}))
    n=len(cols); A_ub=[]; b_ub=[]; A_eq=[]; b_eq=[]
    def addle(f,rhs): A_ub.append([f(c,d) for c,d in cols]); b_ub.append(rhs)
    def addeq(f,rhs): A_eq.append([f(c,d) for c,d in cols]); b_eq.append(rhs)
    addeq(lambda c,d: 1.0*(c=='IA'), q); addeq(lambda c,d: 1.0*(c=='TP'), t); addeq(lambda c,d: 1.0*(c=='IR'), nr)
    for P in size:
        if size[P]==0: continue
        addle(lambda c,d,P=P: d[P], (kap+1)*size[P])                                   # cap kappa+1
        if P!='E': addle(lambda c,d,P=P: d[P]*(c!='IR'), kap*size[P])                  # at most kappa neighbours in R2
        addle(lambda c,d,P=P: 2*d[P]*(size[P]-d[P]), kap*size[P]*(size[P]-1))          # Plotkin inside P
    for P,Q in itertools.combinations(size,2):
        if size[P]==0 or size[Q]==0: continue
        addle(lambda c,d,P=P,Q=Q: d[P]*(size[Q]-d[Q])+(size[P]-d[P])*d[Q], kap*size[P]*size[Q])   # Plotkin across P,Q
    addle(lambda c,d: -1.0*d['T']*(c=='IA'), -t)                                        # every v in T* sees I_alt
    addle(lambda c,d: d['A']*(c=='TP')+d['T']*(c=='IA'), t*qa+t)                           # N2 anti-diagonal bound
    addle(lambda c,d: -1.0*d['E']*(c=='IR'), -e)                                        # every head has an I-neighbour (its own run needs a successor / vertex-minimality)
    pass                                 # z+ is in I_rest and misses K_alt
    res=linprog(c=[0]*n,A_ub=np.array(A_ub,dtype=float),b_ub=np.array(b_ub,dtype=float),A_eq=np.array(A_eq,dtype=float),b_eq=np.array(b_eq,dtype=float),bounds=[(0,None)]*n,method='highs')
    return res.status==0
if __name__=="__main__":
    kap=int(sys.argv[1]); pairs=[tuple(int(x) for x in p.split(',')) for p in sys.argv[2:]]
    for k,m in pairs:
        surv=[]; tot=0
        for q in range(2,m):
            for t in range(1,m):
                f=feasible(kap,k,m,q,t)
                if f is None: continue
                tot+=1
                if f: surv.append((q,t))
        print("kappa=%d k=%d m=%d: profiles (q,t) %d, LP-feasible %d: %s"%(kap,k,m,tot,len(surv),surv),flush=True)
