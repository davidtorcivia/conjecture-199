# cl4 as a library: build(kap,k,m,tau,r,ht,hm) returns (cols, A, B, Aeq, beq) of the structure-free closure LP; plus
#  (1) a check of every row on a real closure-stalled graph (the K_6 design, kappa = 8, (k, m) = (20, 15));
#  (2) the same systems solved in INTEGERS (the variables are numbers of columns of each type).
import sys, itertools, numpy as np, scipy
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
def build(kap,k,m,tau,r,ht,hm):
    M=min(m-1-tau,kap+1); W=min(M+r-kap,kap+1)
    if hm>0 and W<=M: return None
    if ht>0 and M+r-kap>=kap+1: return None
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
                            if a<ht-(r-d): continue
                            if d==r and b<hm: continue
                        cols.append((cl,(a,b,c,e)))
    if not cols: return None
    A=[];B=[];names=[]
    def le(f,rhs,name): A.append([f(cl,t) for cl,t in cols]); B.append(rhs); names.append(name)
    for i in range(4):
        if sz[i]==0: continue
        le(lambda cl,t,i=i:t[i], sz[i]*cap[i],"capacity block %d"%i)
        le(lambda cl,t,i=i:t[i]*cl, (sz[i]-(1 if i==3 else 0))*min(kap,cap[i]),"anticode with u*, block %d"%i)
        if sz[i]>1: le(lambda cl,t,i=i:2*t[i]*(sz[i]-t[i]), kap*sz[i]*(sz[i]-1),"pair count inside block %d"%i)
        le(lambda cl,t,i=i:-1.0*t[i]*(sum(t)==kap), -sz[i],"vertex-minimality block %d"%i)
        for j in range(i+1,4):
            if sz[j]: le(lambda cl,t,i=i,j=j:t[i]*(sz[j]-t[j])+(sz[i]-t[i])*t[j], kap*sz[i]*sz[j],"pair count blocks %d,%d"%(i,j))
    le(lambda cl,t:-1.0*(cl==1 and t[3]==0), -1,"x* exists")
    le(lambda cl,t:1.0*(t[3]==0), r-1,"strict Hall on rows adjacent to x*")
    le(lambda cl,t:1.0*cl*sum(t), r*(tau+1)-ht*(tau+1-kap),"(L)")
    Ae=[[1.0*cl for cl,t in cols],[1.0*(1-cl) for cl,t in cols]]
    return cols,np.array(A,float),np.array(B,float),np.array(Ae,float),np.array([nlo,nhi],float),names
def lp(sys_):
    cols,A,B,Ae,be,_=sys_
    res=linprog(c=[0]*len(cols),A_ub=A,b_ub=B,A_eq=Ae,b_eq=be,bounds=[(0,None)]*len(cols),method='highs')
    return res.status==0
def ip(sys_,extra=None,tl=120):
    cols,A,B,Ae,be,_=sys_
    cons=[LinearConstraint(A,-np.inf,B),LinearConstraint(Ae,be,be)]
    if extra is not None: cons.append(extra)
    res=milp(c=np.zeros(len(cols)),constraints=cons,integrality=np.ones(len(cols)),bounds=Bounds(0,np.inf),options={"time_limit":tl})
    return res.status,res.x
if __name__=="__main__" and sys.argv[1]=="k6":
    kap,k,m=8,20,15
    pts=list(itertools.combinations(range(6),2)); trip=list(itertools.combinations(range(6),3))
    row=[frozenset(i for i,e in enumerate(pts) if set(e)<=set(T) or not set(e)&set(T)) for T in trip]
    bad=0; tested=0
    for us in range(k):
        for xs in range(m):
            if xs in row[us]: continue
            tau=m-len(row[us])-1; r=sum(1 for u in range(k) if xs in row[u])
            lo=[y for y in range(m) if y not in row[us]]; L1=[u for u in range(k) if xs in row[u]]; L2=[u for u in range(k) if xs not in row[u]]
            s=build(kap,k,m,tau,r,0,0); cols,A,B,Ae,be,names=s
            x=np.zeros(len(cols))
            for y in range(m):
                t=(0,0,sum(1 for u in L1 if y in row[u]),sum(1 for u in L2 if y in row[u]))
                key=(1 if y in lo else 0,t)
                assert key in cols,("column type missing",key)
                x[cols.index(key)]+=1
            viol=[(names[i],float(A[i]@x),float(B[i])) for i in range(len(B)) if A[i]@x>B[i]+1e-9]
            eqok=np.allclose(Ae@x,be)
            tested+=1
            if viol or not eqok:
                bad+=1
                if bad<=3: print("pair (u*,x*) =",trip[us],pts[xs],"tau,r =",tau,r,"violated:",viol,"equalities ok:",eqok)
    print("K_6 design through cl4: (u*, x*) pairs tested %d, with a violated row %d"%(tested,bad))
