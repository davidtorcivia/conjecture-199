# 4-block histogram LP for the split case (z on C1).  K-blocks: A=K_alt (q), T=T* (t), R=K_rest (rho), E=E+ (e).
# Column classes: I_alt (q columns; degrees (a,th), none in R,E), TP=(T*)+ (t columns; (a,b,th), none in E), I_rest (m-q-t columns; (a,b,th,h)).
# All constraints are ones proved by hand in notes 45-46 and my addenda.  Infeasible => that (kappa,k,m,q,t) profile is impossible.
import sys, itertools
import numpy as np
from scipy.optimize import linprog
def feasible(kap,k,m,q,t):
    e=k-m+1; rho=m-1-q-t; nr=m-q-t
    if rho<0 or nr<1 or q<2 or t<1 or q+t<kap: return None
    size={'A':q,'T':t,'R':rho,'E':e}
    cols=[]   # (class, dict of block degrees)
    for a in range(2,q+1):
        for th in range(0,t+1):
            if kap<=a+th<=m-1: cols.append(('IA',{'A':a,'T':th,'R':0,'E':0}))
    for pa in range(1,q+1):
      for a in range(0,(q-2 if pa==1 else q-pa)+1):
        for b in range(0,rho+1):
            for th in range(1,t+1):
                if kap<=a+b+th<=m-1: cols.append(('TP',{'A':a,'T':th,'R':b,'E':0,'pa':pa}))
    for a in range(0,q+1):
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
    addle(lambda c,d: -1.0*d['T']*(c=='IA'), -t)
    addeq(lambda c,d: 1.0*d['T']*(c=='IA') - 1.0*d.get('pa',0)*(c=='TP'), 0)          # sum of pa over T* equals e(T*, I_alt)                                        # every v in T* sees I_alt
    addle(lambda c,d: d['A']*(c=='TP')+d['T']*(c=='IA'), t*q)                           # N2 anti-diagonal bound
    addle(lambda c,d: -1.0*d['E']*(c=='IR'), -e)                                        # every head has an I-neighbour (its own run needs a successor / vertex-minimality)
    addle(lambda c,d: -1.0*(c in ('IR','TP') and d['A']==0), -1)                                 # z+ is in I_rest and misses K_alt
    # --- additional hand-proved inequalities (note 48) ---
    # (P) predecessor obstruction: some v0 in T* has v0^- in I_rest; v0^- misses all tails (so d_R + d_E <= rho) and, by N2, two vertices of K_alt
    addle(lambda c,d: -1.0*(c=='IR' and d['A']<=q-2 and d['R']+d['E']<=rho and d['T']>=1), -1)
    # (C) cycle edges: each v in T* sees v^- and v^+ (both in I1); each vertex of K_rest sees at least one I1-vertex on C1 (two if isolated)
    addle(lambda c,d: -1.0*d['T']*(c in ('TP','IR')), -2*t)
    if rho>0: addle(lambda c,d: -1.0*d['R']*(c in ('TP','IR')), -rho)
    # (V) vertex-minimality: every K-vertex has a neighbour x with d_K(x) = kappa exactly
    for P in size:
        if size[P]>0: addle(lambda c,d,P=P: -1.0*d[P]*(d['A']+d['T']+d['R']+d['E']==kap), -size[P])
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
