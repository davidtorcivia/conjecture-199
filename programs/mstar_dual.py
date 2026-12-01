# Which inequalities kill a tuple?  For a tuple and a theta, rank the class splits (rH, rL) by how close the sharper LP is to feasible
# (elastic LP: minimise the common slack s added to every inequality), and print the Farkas multipliers of the hardest splits.
import sys, numpy as np
from scipy.optimize import linprog
import mstar3
def build(kap,r,q,p,Dl,theta,rH,rL):
    r0=r-rH-rL; om=mstar3.omega(kap,p,Dl)
    Dss = kap if kap%2==0 else kap-1; Dsu = kap if kap%2==1 else kap-1
    cols=[]
    for t in range(p+1):
        for aH in range(rH+1):
            for aL in range((rL if t<theta else 0)+1):
                for a0 in range((r0 if t==0 else 0)+1):
                    if aH+aL+a0<2: continue
                    for b in range(q+1):
                        if aH+aL+a0+b+t>=kap: cols.append((aH,aL,a0,b,t))
    A=[];B=[];names=[]
    def le(name,f,rhs): A.append([f(*c) for c in cols]); B.append(rhs); names.append(name)
    sz=[rH,rL,r0,q]; nm=['H','L','0','U']; D=[[Dss,Dss,Dss,Dsu]]*3+[[Dsu,Dsu,Dsu,Dss]]
    for i in range(4):
        if sz[i]>1: le('Plotkin(%s,%s)'%(nm[i],nm[i]),lambda *c,i=i:2*c[i]*(sz[i]-c[i]), D[i][i]*sz[i]*(sz[i]-1))
        for j in range(i+1,4):
            if sz[i] and sz[j]: le('Plotkin(%s,%s)'%(nm[i],nm[j]),lambda *c,i=i,j=j:c[i]*(sz[j]-c[j])+(sz[i]-c[i])*c[j], D[i][j]*sz[i]*sz[j])
    if rH: le('overlap(H)',lambda aH,aL,a0,b,t:-1.0*aH*t, -om*theta*rH); le('H has t>=theta',lambda aH,aL,a0,b,t:-1.0*aH*(t>=theta), -rH)
    if rL: le('overlap(L)',lambda aH,aL,a0,b,t:-1.0*aL*t, -om*rL);       le('L has t>=1',lambda aH,aL,a0,b,t:-1.0*aL*(t>=1), -rL)
    Ae=[[1.0]*len(cols)]+[[c[i] for c in cols] for i in range(5)]
    be=[r+q+p+1, rH*(kap+1), rL*(kap+1), r0*(kap+1), q*kap, p*kap-Dl]
    return cols,np.array(A,float),np.array(B,float),names,np.array(Ae,float),np.array(be,float)
kap=int(sys.argv[1]); r,q,p,Dl=[int(v) for v in sys.argv[2].split(',')]; theta=int(sys.argv[3])
res=[]
for rH in range(0,r+1):
    for rL in range(0,r-rH+1):
        cols,A,B,names,Ae,be=build(kap,r,q,p,Dl,theta,rH,rL)
        if not cols: continue
        n=len(cols)
        # elastic: scale each inequality by its rhs magnitude so slacks are comparable
        sc=np.maximum(1.0,np.abs(B))
        A2=np.hstack([A/sc[:,None],-np.ones((A.shape[0],1))])
        el=linprog(c=[0]*n+[1],A_ub=A2,b_ub=B/sc,A_eq=np.hstack([Ae,np.zeros((Ae.shape[0],1))]),b_eq=be,bounds=[(0,None)]*n+[(None,None)],method='highs')
        if el.status==0: res.append((el.fun,rH,rL,[(names[i],round(-el.ineqlin.marginals[i],3)) for i in range(len(names)) if abs(el.ineqlin.marginals[i])>1e-6]))
        else: res.append((9.9,rH,rL,'equalities infeasible'))
res.sort()
print("kappa=%d tuple %s theta=%d omega=%d: splits %d; feasible (min slack <= 0): %d"%(kap,(r,q,p,Dl),theta,mstar3.omega(kap,p,Dl),len(res),sum(1 for x in res if x[0]<=1e-9)))
for x in res[:6]: print("  min relative violation %.4f at (rH,rL,r0)=(%d,%d,%d): %s"%(x[0],x[1],x[2],r-x[1]-x[2],x[3]))
