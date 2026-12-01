# hist4h + closure partition with lo/hi column typing (Theorems D, D', anticode with u*)
# 4-block histogram LP with the mirror structure (z on C1).  Extra parameters: h = number of chain starts (predecessors of T* lying in I_rest),
# l = number of long runs of C1.  Column classes: IA (q), TPd (t-h: successors of T* that are also predecessors of T*), TPs (h), PM (h: predecessors in I_rest), IR (rest).
# Tails = l run-starts (in K_rest) + (e-l) interior heads (in E+).  Predecessor columns miss all tails: d_R <= rho-l, d_E <= l.
import sys, itertools
import numpy as np
from scipy.optimize import linprog
def feasible_hl(kap,k,m,q,t,h,l,zr,tau=None,r=None,star=None,pu=None):
    # zr = 1 if z itself starts a long run (then only lR = l-1 run starts lie in K_rest)
    e=k-m+1; rho=m-1-q-t; nr=m-q-t; lR=l-zr
    size={'A':q,'T':t,'R':rho,'E':e}
    cols=[]
    for a in range(2,q+1):
        for th in range(0,t+1):
            if kap<=a+th<=m-1: cols.append(('IA',{'A':a,'T':th,'R':0,'E':0}))
    def cyc(a_):
        if q<=3: return min(a_+1,q)
        return a_+1 if a_==1 else a_
    for pa in range(1,q+1):
        for sa in range(1,q+1):
            for a in range(0,q-max(cyc(pa),cyc(sa))+1):
                for b in range(0,rho-lR+1):
                    for th in range(2,t+1):
                        if kap<=a+b+th<=m-1: cols.append(('TPd',{'A':a,'T':th,'R':b,'E':0,'pa':pa,'sa':sa}))
    for pa in range(1,q+1):
        for a in range(0,q-cyc(pa)+1):
            for b in range(0,rho+1):
                for th in range(1,t+1):
                    if kap<=a+b+th<=m-1: cols.append(('TPs',{'A':a,'T':th,'R':b,'E':0,'pa':pa,'sa':0}))
    for sa in range(1,q+1):
      for a in range(0,q-cyc(sa)+1):
        for b in range(0,rho-lR+1):
            for th in range(1,t+1):
                for hh in range(0,l+1):
                    if kap<=a+b+th+hh<=m-1: cols.append(('PM',{'A':a,'T':th,'R':b,'E':hh,'pa':0,'sa':sa}))
    for a in range(0,q+1):
        for b in range(0,rho+1):
            for th in range(0,t+1):
                for hh in range(0,e+1):
                    if kap<=a+b+th+hh<=m-1: cols.append(('IR',{'A':a,'T':th,'R':b,'E':hh}))
    # ---- closure partition (Theorems D, D', full-column lemma).  Parameters: tau, r = d_C(x*) - 1 (kappa <= r <= tau),
    #      star = index of the column type of x* (a lo-column), pu = block containing u*.
    #      Every column type is split into lo (not C-adjacent to u*; needs degree <= r) and hi.
    deg=lambda d: d['A']+d['T']+d['R']+d['E']
    cols=[(c,dict(d,lo=0)) for c,d in cols]+[(c,dict(d,lo=1)) for c,d in cols if deg(d)<=r]
    if star=='count': return [i for i,(c,d) in enumerate(cols) if d['lo']==1]
    n=len(cols); A_ub=[]; b_ub=[]; A_eq=[]; b_eq=[]
    def addle(f,rhs): A_ub.append([f(c,d) for c,d in cols]); b_ub.append(rhs)
    def addeq(f,rhs): A_eq.append([f(c,d) for c,d in cols]); b_eq.append(rhs)
    for cls,cnt in (('IA',q),('TPd',t-h),('TPs',h),('PM',h),('IR',nr-h)): addeq(lambda c,d,cls=cls: 1.0*(c==cls), cnt)
    R2=('IA','TPd','TPs'); I1=('TPd','TPs','PM','IR')
    for P in size:
        if size[P]==0: continue
        addle(lambda c,d,P=P: d[P], (kap+1)*size[P])
        if P!='E': addle(lambda c,d,P=P: d[P]*(c in R2), kap*size[P])
        addle(lambda c,d,P=P: 2*d[P]*(size[P]-d[P]), kap*size[P]*(size[P]-1))
    for P,Q in itertools.combinations(size,2):
        if size[P]==0 or size[Q]==0: continue
        addle(lambda c,d,P=P,Q=Q: d[P]*(size[Q]-d[Q])+(size[P]-d[P])*d[Q], kap*size[P]*size[Q])
    addle(lambda c,d: -1.0*d['T']*(c=='IA'), -t)
    addeq(lambda c,d: 1.0*d['T']*(c=='IA') - 1.0*d.get('pa',0), 0)      # sum over v of a_v, counted at successors
    addeq(lambda c,d: 1.0*d['T']*(c=='IA') - 1.0*d.get('sa',0), 0)      # the same sum counted at predecessors
    addle(lambda c,d: d['A']*(c in ('TPd','TPs'))+d['T']*(c=='IA'), t*q)          # N2 at successors
    addle(lambda c,d: d['A']*(c in ('TPd','PM'))+d['T']*(c=='IA'), t*q)           # N2 at predecessors
    addle(lambda c,d: -1.0*d['E']*(c in ('PM','IR')), -e)                          # every head has an I-neighbour
    addle(lambda c,d: -1.0*(c in I1 and d['A']==0), -2)                            # z^- and z^+ both miss K_alt
    addle(lambda c,d: -1.0*d['T']*(c in I1), -2*t)                                 # v sees v^- and v^+
    if rho>0: addle(lambda c,d: -1.0*d['R']*(c in I1), -(2*(rho-lR)+lR))            # isolated K_rest vertices see two cycle-neighbours, run starts one
    addle(lambda c,d: -1.0*(c in ('PM','IR') and d['E']>=1), -l)                   # the l last heads have distinct successors in I_rest
    for P in size:
        if size[P]>0: addle(lambda c,d,P=P: -1.0*d[P]*(d['A']+d['T']+d['R']+d['E']==kap), -size[P])   # vertex-minimality
    cs,ds=cols[star]; dstar=deg(ds); M=min(m-1-tau,kap+1)
    if size[pu]==0 or ds[pu]>=size[pu]: return False                  # u* is not adjacent to x*, so block pu has a non-neighbour of x*
    addeq(lambda c,d: 1.0*d['lo'], tau+1)                              # |I_lo| = tau+1
    addle(lambda c,d: -1.0*((c,d)==(cs,ds)), -1)                       # x* exists
    addle(lambda c,d: 1.0*deg(d), r*(kap+1)+(k-r)*M)                   # k - r clique vertices are not C-adjacent to x*: all light
    for P in size:
        if size[P]==0: continue
        light=max(0,size[P]-ds[P]-(r-dstar))                           # x* has r - d(x*) closure edges
        addle(lambda c,d,P=P: d[P], (size[P]-light)*(kap+1)+light*M)
        # u* misses I_lo; anticode with u*: every clique vertex has <= kappa neighbours in I_lo; u* itself has none; light rows have <= M
        cap=size[P]*kap - (kap if P==pu else 0)
        addle(lambda c,d,P=P: d[P]*d['lo'], cap)
        # full lo-columns (degree exactly r) are adjacent to every heavy vertex; so in block P the heavy vertices number <= min over full columns of d_P.
        # linear consequence used here: block total <= d_P(y)(kap+1) + (size_P - d_P(y)) M for every full column y  -- imposed through x* when x* is full
    # Layered closure inequality (Neon note 60, (L) at s = r - kappa):  H := clique vertices of weight > M + r - kappa (all C-adjacent to x*).
    #   |H| (tau+1-kappa) <= r (tau+1) - sum_{y in I_lo} d_K(y);  total weight <= |H|(kappa+1) + (r-|H|) W + (k-r) M,  W = min(M+r-kappa, kappa+1).
    W=min(M+r-kap,kap+1); Dw=kap+1-W
    addle(lambda c,d: (tau+1-kap)*deg(d) + Dw*deg(d)*d['lo'], (tau+1-kap)*(r*W+(k-r)*M) + Dw*r*(tau+1))
    res=linprog(c=[0]*n,A_ub=np.array(A_ub,dtype=float),b_ub=np.array(b_ub,dtype=float),A_eq=np.array(A_eq,dtype=float),b_eq=np.array(b_eq,dtype=float),bounds=[(0,None)]*n,method='highs')
    return res.status==0
def feasible(kap,k,m,q,t):
    e=k-m+1; rho=m-1-q-t; nr=m-q-t
    if rho<0 or nr<1 or q<2 or t<1 or q+t<kap: return None
    out=[]
    for h in range(1,min(t,nr)+1):
        for l in range(1,e+1):
            for zr in (0,):
                if l-zr<0 or l-zr>rho: continue
                if feasible_hl(kap,k,m,q,t,h,l,zr): out.append((h,l,zr))
    return out
if __name__=="__main__":
    kap=int(sys.argv[1])
    for arg in sys.argv[2:]:
        k,m,q,t=[int(x) for x in arg.split(',')]
        print("kappa=%d k=%d m=%d q=%d t=%d: feasible (h,l): %s"%(kap,k,m,q,t,feasible(kap,k,m,q,t)),flush=True)
