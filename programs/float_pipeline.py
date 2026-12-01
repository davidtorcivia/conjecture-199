# Floating-point pipeline for split graphs at a given kappa, parallel over the clique size k:
#   stage A (shape4j logic): profiles surviving histlp, hist4c, hist4j;  stage B (run4k logic): refined closure;  stage C (run4m logic): layered closure.
# usage: float_pipeline.py kappa outdir jobs
import sys, os, subprocess, re, ast
def worker(kap,k):
    import histlp, hist4c, hist4j, hist4k, hist4m
    e_out=[]
    for m in range(kap+1,k):
        if 2*k>3*m-3 or m>2*kap: continue
        if not any(histlp.run(kap,k,m,r) for r in range(kap,m)): continue
        e=k-m+1
        for q in range(2,m):
            for t in range(1,m):
                if not hist4c.feasible(kap,k,m,q,t): continue
                rho=m-1-q-t; nr=m-q-t; aliveJ=[]
                for h in range(1,min(t,nr)+1):
                    for l in range(1,e+1):
                        if l>rho: continue
                        taus=[tau for tau in range(kap,m-1) if hist4j.feasible_hl(kap,k,m,q,t,h,l,0,tau)]
                        if taus: aliveJ.append((h,l,taus))
                if not aliveJ: continue
                print("J-ALIVE kappa=%d k=%d m=%d q=%d t=%d: %s"%(kap,k,m,q,t,aliveJ),flush=True)
                aliveK=[]
                for (h,l,taus) in aliveJ:
                    for tau in taus:
                        idx=hist4k.feasible_hl(kap,k,m,q,t,h,l,0,tau,'count')
                        if any(hist4k.feasible_hl(kap,k,m,q,t,h,l,0,tau,i) for i in idx): aliveK.append((h,l,tau))
                if not aliveK: print("  K-dead k=%d m=%d q=%d t=%d"%(k,m,q,t),flush=True); continue
                print("K-ALIVE kappa=%d k=%d m=%d q=%d t=%d: %s"%(kap,k,m,q,t,aliveK),flush=True)
                final=[]
                for (h,l,tau) in aliveK:
                    for r in range(kap,tau+1):
                        idx=hist4m.feasible_hl(kap,k,m,q,t,h,l,0,tau,r,'count')
                        for pu in ('A','T','R','E'):
                            ok=[i for i in idx if hist4m.feasible_hl(kap,k,m,q,t,h,l,0,tau,r,i,pu)]
                            if ok: final.append((h,l,tau,r,pu,len(ok)))
                print("%s kappa=%d k=%d m=%d q=%d t=%d: %s"%("M-ALIVE" if final else "  M-dead",kap,k,m,q,t,final),flush=True)
    print("done k=%d"%k,flush=True)
if __name__=="__main__":
    kap=int(sys.argv[1])
    if sys.argv[2]=="--k": worker(kap,int(sys.argv[3])); sys.exit()
    outdir=sys.argv[2]; par=int(sys.argv[3]); os.makedirs(outdir,exist_ok=True)
    ks=list(range(2*kap+1,4*kap-4)); running=[]
    # middle values of k are the heavy ones: start them first
    ks.sort(key=lambda k:abs(k-2.6*kap))
    for k in ks:
        while len([p for p in running if p.poll() is None])>=par:
            import time; time.sleep(5)
        f=open(os.path.join(outdir,"k%d.log"%k),"w")
        running.append(subprocess.Popen([sys.executable,"-u",os.path.abspath(__file__),str(kap),"--k",str(k)],stdout=f,stderr=subprocess.STDOUT,cwd=os.path.dirname(os.path.abspath(__file__))))
    for p in running: p.wait()
    print("all k done",flush=True)
