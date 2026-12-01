# Simulated annealing search for realisations of a collapse cell (kappa, k, m), then closure + Hamiltonian path test on each.
import sys, random, math, time, itertools
import numpy as np
from realise import closure_and_ham
def anneal(kap,k,m,rng,steps=400000,rowmax=None):
    M=m-1-kap if rowmax is None else rowmax
    # start: each column gets kappa..kappa+1 random rows, biased to keep rows <= M
    A=np.zeros((k,m),dtype=np.int8)
    for x in range(m):
        for u in rng.sample(range(k),kap): A[u,x]=1
    row=A.sum(1).astype(int); col=A.sum(0).astype(int)
    D=(A[:,None,:]!=A[None,:,:]).sum(2).astype(int)
    def energy():
        return int(np.maximum(row-M,0).sum()+np.maximum(kap-col,0).sum()+np.triu(np.maximum(D-kap,0),1).sum())
    E=energy(); T0=1.2
    for it in range(steps):
        if E==0: return A
        T=T0*(1-it/steps)+0.05
        u=rng.randrange(k); x=rng.randrange(m)
        s=1-2*int(A[u,x])           # +1 if setting to 1
        dE=0
        dE+=max(row[u]+s-M,0)-max(row[u]-M,0)
        dE+=max(kap-(col[x]+s),0)-max(kap-col[x],0)
        diff=(A[:,x]!=A[u,x]).astype(int)     # currently different in column x -> after flip become equal
        newD=D[u]+np.where(diff==1,-1,1); newD[u]=0
        dE+=int(np.maximum(newD-kap,0).sum()-np.maximum(D[u]-kap,0).sum())
        if dE<=0 or rng.random()<math.exp(-dE/T):
            A[u,x]^=1; row[u]+=s; col[x]+=s; D[u]=newD; D[:,u]=newD; E+=dE
    return A if E==0 else None
if __name__=="__main__":
    kap,k,m=map(int,sys.argv[1:4]); want=int(sys.argv[4]) if len(sys.argv)>4 else 10; maxtry=int(sys.argv[5]) if len(sys.argv)>5 else 60
    rng=random.Random(kap*10000+k*100+m); random.seed(1)
    t0=time.time(); got=0; stalled=0; nonham=0; tries=0; prof=set()
    while got<want and tries<maxtry:
        tries+=1
        A=anneal(kap,k,m,rng)
        if A is None: continue
        rows=[set(int(x) for x in np.nonzero(A[u])[0]) for u in range(k)]
        assert all(len(r)<=m-1-kap for r in rows) and all(len(r1^r2)<=kap for r1,r2 in itertools.combinations(rows,2))
        cols=A.sum(0); assert cols.min()>=kap
        comp,sl,found=closure_and_ham(kap,k,m,rows)
        got+=1; stalled+=(not comp); nonham+=(not found)
        prof.add((tuple(sorted(set(len(r) for r in rows))),tuple(sorted(set(int(c) for c in cols)))))
        if not found: print("   NO HAMILTONIAN PATH FOUND BY HEURISTIC:",[sorted(r) for r in rows],flush=True)
        if not comp: print("   closure stalls: deficiency min %s max %s; pairs at deficiency 1: %d of %d; path found: %s; rows %s"%(sl[0],sl[1],sl[2],sl[3],found,[sorted(r) for r in rows]),flush=True)
    print("kappa=%d (k,m)=(%d,%d): annealing runs %d, realisations %d; closure incomplete in %d; no Hamiltonian path found in %d; (row sizes, column sums) seen: %s  (%.0fs)"%(kap,k,m,tries,got,stalled,nonham,sorted(prof)[:4],time.time()-t0),flush=True)
