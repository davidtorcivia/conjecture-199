# Structure-free closure LP, version 4 (path version): cl3 + layered closure inequality (L) (Neon note 60) + general form of the full-column lemma.
# Row blocks: HT = weight > M + r - kappa (ht rows, cap kappa+1); HM = M < weight <= M + r - kappa (hm rows); L1 = light, C-adjacent to x* (r-ht-hm rows);
#             L2 = not C-adjacent to x* (k-r rows, light, contains u*).
# lo-column with d_K = r - c: misses at most c vertices of HT (general form, since c <= r - kappa); if c = 0 it contains HT and HM.
import sys, numpy as np
from scipy.optimize import linprog
def feas(kap,k,m,tau,r,ht,hm):
    M=min(m-1-tau,kap+1); W=min(M+r-kap,kap+1)
    if hm>0 and W<=M: return False
    if ht>0 and M+r-kap>=kap+1: return False
    sz=[ht,hm,r-ht-hm,k-r]; cap=[kap+1,W,M,M]; nlo=tau+1; nhi=m-tau-1
    cols=[]
    for cl,dmax in ((1,r),(0,min(m-1,k))):
        for a in range(ht+1):
            for b in range(hm+1):
                for c in range(sz[2]+1):
                    for e in range(sz[3]+1):
                        d=a+b+c+e
                        if not kap<=d<=dmax: continue
                        if cl==1:
                            if a<ht-(r-d): continue                 # general form
                            if d==r and b<hm: continue              # full column contains all heavy rows
                        cols.append((cl,(a,b,c,e)))
    if not cols: return False
    A=[];B=[]
    def le(f,rhs): A.append([f(cl,t) for cl,t in cols]); B.append(rhs)
    for i in range(4):
        if sz[i]==0: continue
        le(lambda cl,t,i=i:t[i], sz[i]*cap[i])
        le(lambda cl,t,i=i:t[i]*cl, (sz[i]-(1 if i==3 else 0))*min(kap,cap[i]))      # anticode with u* (u* in L2 sees no lo column)
        if sz[i]>1: le(lambda cl,t,i=i:2*t[i]*(sz[i]-t[i]), kap*sz[i]*(sz[i]-1))
        le(lambda cl,t,i=i:-1.0*t[i]*(sum(t)==kap), -sz[i])                          # vertex-minimality
        for j in range(i+1,4):
            if sz[j]: le(lambda cl,t,i=i,j=j:t[i]*(sz[j]-t[j])+(sz[i]-t[i])*t[j], kap*sz[i]*sz[j])
    le(lambda cl,t:-1.0*(cl==1 and t[3]==0), -1)                                    # x*
    le(lambda cl,t:1.0*(t[3]==0), r-1)                                              # strict Hall on the r rows C-adjacent to x*
    le(lambda cl,t:1.0*cl*sum(t), r*(tau+1)-ht*(tau+1-kap))                         # (L) at s = r - kappa
    Ae=[[1.0*cl for cl,t in cols],[1.0*(1-cl) for cl,t in cols]]
    res=linprog(c=[0]*len(cols),A_ub=np.array(A,float),b_ub=np.array(B,float),A_eq=np.array(Ae),b_eq=[nlo,nhi],bounds=[(0,None)]*len(cols),method='highs')
    return res.status==0
if __name__=="__main__":
    for kap in [int(x) for x in sys.argv[1:]]:
        alive=[]; tot=0
        for k in range(2*kap+1,4*kap-4):
            for m in range(kap+1,k):
                if 2*k>3*m-3: continue
                tot+=1
                ok=[(tau-kap,r-kap,ht,hm) for tau in range(kap,m-1) for r in range(kap,tau+1) for ht in range(0,r+1) for hm in range(0,r-ht+1) if feas(kap,k,m,tau,r,ht,hm)]
                if ok: alive.append(((k,m),ok[:4]))
        print(kap,"pairs",tot,"alive",len(alive),alive,flush=True)
