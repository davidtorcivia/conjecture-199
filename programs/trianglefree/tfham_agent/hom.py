# hom.py [Jmax] < lines : for each graph find the smallest j in 2..Jmax with a homomorphism G -> Andrasfai(j) (SAT), 
# print fibre sizes of the homomorphism found and whether G is regular; "NOHOM<=Jmax" if none. Also reports 3-colourability.
import sys
from pysat.solvers import Cadical153
from conv import parse
def andr(j):
    N=3*j-1; return N,{(a,b) for a in range(N) for b in range(N) if j<=(a-b)%N<2*j}
def hom(n,E,N,HE,sym=True):
    s=Cadical153(); x=lambda v,c: v*N+c+1
    for v in range(n):
        s.add_clause([x(v,c) for c in range(N)])
    non=[(c,d) for c in range(N) for d in range(N) if (c,d) not in HE]
    for (u,v) in E:
        for c,d in non: s.add_clause([-x(u,c),-x(v,d)])
    if sym and E: s.add_clause([x(E[0][0],0)])   # vertex-transitive target: fix image of one vertex
    if s.solve():
        m=s.get_model(); f=[next(c for c in range(N) if m[x(v,c)-1]>0) for v in range(n)]
        assert all((f[u],f[v]) in HE for u,v in E)
        return f
    return None
def k3col(n,E):
    N=3; HE={(a,b) for a in range(3) for b in range(3) if a!=b}; return hom(n,E,N,HE) is not None
if __name__=="__main__":
    J=int(sys.argv[1]) if len(sys.argv)>1 else 0   # 0: adaptive, up to (n+1)//3+2
    for line in sys.stdin:
        if not line.strip(): continue
        lab,n,E=parse(line); res=None
        if not k3col(n,E):
            print("%s n=%d NOT 3-COLOURABLE => no homomorphism to any Andrasfai graph (all are 3-colourable)"%(lab,n),flush=True); continue
        Jg=max(J,(n+1)//3+1) if J<0 else J
        for j in range(2,(abs(J) if J>0 else (n+1)//3+2)+1):
            N,HE=andr(j); f=hom(n,E,N,HE)
            if f is not None: res=(j,f); break
        if res:
            j,f=res; sizes=[f.count(c) for c in range(3*j-1)]
            print("%s n=%d minj=%d fibres=%s"%(lab,n,j,sizes),flush=True)
        else:
            print("%s n=%d 3-colourable but NOHOM to Andrasfai(j) for j<=%d"%(lab,n,(abs(J) if J>0 else (n+1)//3+2)),flush=True)
