# Structure-free closure LP, version 3 (path version).  Max C-non-adjacent pair (u*, x*):
#   r := d_C(x*) - 1  (kappa <= r <= tau),  tau := n - d_C(u*) - 1.
#   I_lo = C-non-neighbours of u*: tau+1 columns, each with d_K <= r;  I_hi: m-tau-1 columns.
#   Rows C-non-adjacent to x* (k - r of them, block L2, incl. u*) have weight <= M = m-1-tau.
#   Rows C-adjacent to x* (r of them): h "heavy" (weight > M allowed, block H) and r-h light (block L1, weight <= M).
#   A lo-column with d_K = r is "full": no closure edges, and every row not adjacent to it is light => it is adjacent to all of H.
#   Anticode with u* (which misses I_lo): every row has at most kappa neighbours in I_lo.  x* in I_lo misses L2.
import sys, numpy as np
from scipy.optimize import linprog
def feas(kap,k,m,tau,r,h):
    M=min(m-1-tau,kap+1); sz={'H':h,'L1':r-h,'L2':k-r}; nlo=tau+1; nhi=m-tau-1
    cols=[]
    for cl,cap in (('lo',r),('hi',min(m-1,k))):
        for a in range(h+1):
            for b in range(r-h+1):
                for c in range(k-r+1):
                    d=a+b+c
                    if not kap<=d<=cap: continue
                    if cl=='lo' and d==r and a<h: continue            # full lo-columns contain H
                    cols.append((cl,a,b,c))
    A=[];B=[]
    def le(f,rhs): A.append([f(*t) for t in cols]); B.append(rhs)
    le(lambda cl,a,b,c:a, h*(kap+1)); le(lambda cl,a,b,c:b, (r-h)*M); le(lambda cl,a,b,c:c, (k-r)*M)
    le(lambda cl,a,b,c:a*(cl=='lo'), h*kap); le(lambda cl,a,b,c:b*(cl=='lo'), (r-h)*min(kap,M)); le(lambda cl,a,b,c:c*(cl=='lo'), (k-r-1)*min(kap,M))
    le(lambda cl,a,b,c:-1.0*(cl=='lo' and c==0), -1)                 # x*
    blocks=[('H',1),('L1',2),('L2',3)]
    for P,ip in blocks:
        if sz[P]>1: le(lambda *t,ip=ip,P=P: 2*t[ip]*(sz[P]-t[ip]), kap*sz[P]*(sz[P]-1))
    for (P,ip),(Q,iq) in ((blocks[0],blocks[1]),(blocks[0],blocks[2]),(blocks[1],blocks[2])):
        if sz[P] and sz[Q]: le(lambda *t,ip=ip,iq=iq,P=P,Q=Q: t[ip]*(sz[Q]-t[iq])+(sz[P]-t[ip])*t[iq], kap*sz[P]*sz[Q])
    le(lambda cl,a,b,c:1.0*(c==0), r-1)                              # strict Hall on the r rows C-adjacent to x*
    for P,ip in blocks:
        if sz[P]: le(lambda *t,ip=ip,P=P: -1.0*t[ip]*(t[1]+t[2]+t[3]==kap), -sz[P])   # vertex-minimality
    Ae=[[1.0*(t[0]=='lo') for t in cols],[1.0*(t[0]=='hi') for t in cols]]
    if not cols: return False
    res=linprog(c=[0]*len(cols),A_ub=np.array(A,float),b_ub=np.array(B,float),A_eq=np.array(Ae),b_eq=[nlo,nhi],bounds=[(0,None)]*len(cols),method='highs')
    return res.status==0
if __name__=="__main__":
    for kap in range(4,11):
        alive=[]; tot=0
        for k in range(2*kap+1,4*kap-4):
            for m in range(kap+1,k):
                if 2*k>3*m-3: continue
                tot+=1
                ok=[(tau-kap,r-kap,h) for tau in range(kap,m-1) for r in range(kap,tau+1) for h in range(0,r+1) if feas(kap,k,m,tau,r,h)]
                if ok: alive.append((k-2*kap,2*kap-m,ok[:5]))
        print(kap,"pairs",tot,"alive",len(alive),alive[:8],flush=True)
