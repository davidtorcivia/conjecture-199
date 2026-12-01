# Float exploration for larger kappa.  Prefilter: Neon's inequality f(w) <= 0 is implied by the basic LP
# (joint Plotkin on W with bound kappa, r <= w, sum w_C t_C >= (kappa-p)(p kappa - Delta)), so tuples with f(w) > 0 are skipped.
# For each remaining tuple: basic LP, then the sharper LP; records which theta kills.
import sys, time, mstar, mstar3
kap=int(sys.argv[1]); t0=time.time(); npre=0; basic=[]; left=[]; killers={}
for p in range(2,kap-2):
    for Dl in range(p,kap-2):
        for r in range(kap+Dl,2*kap-1):
            for q in range(0,2*kap-1-r):
                if q+Dl>kap-2 or r+q+p<2*kap+1: continue
                w=r+q
                if kap*w*w-(2*kap*kap-kap-2*Dl)*w+2*(kap-p)*(p*kap-Dl)>0: continue
                npre+=1
                if not mstar.feas(kap,r,q,p,Dl)[0]: continue
                basic.append((r,q,p,Dl)); dead=None
                for theta in range(2,p+1):
                    if not any(mstar3.feas(kap,r,q,p,Dl,theta,rH,rL) for rH in range(0,r+1) for rL in range(0,r-rH+1)): dead=theta; break
                if dead is None: left.append((r,q,p,Dl)); print("  SURVIVES sharper LP:",(r,q,p,Dl),flush=True)
                else: killers[dead]=killers.get(dead,0)+1
    print("  p=%d done, %.0fs, basic survivors so far %d, alive %d"%(p,time.time()-t0,len(basic),len(left)),flush=True)
print("kappa=%d: passing f<=0: %d; basic-LP feasible: %d; surviving sharper LP: %d %s; killing theta histogram %s"%(kap,npre,len(basic),len(left),left[:10],killers),flush=True)
