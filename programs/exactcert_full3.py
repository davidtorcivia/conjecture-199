# Full certified pipeline for split graphs at a given kappa (exact rational Farkas certificates at every stage):
#   histlp (2-block) -> hist4c (4-block, z on C1) and hist4z (z on an alternating cycle) -> hist4h (mirror structure, per-vertex N2 labels)
#   -> hist4j (dummy-closure, every tau in [kappa, m-2]) -> hist4k (refined closure, every admissible column type x*).
# A (k, m) pair is closed when every profile / sub-case / tau / x* is certified infeasible.
import sys
import exactcert2 as X      # exactcert_full3: repair rows chosen as a partition (needed by the last stage); otherwise identical to exactcert_full2
import histlp, hist4c, hist4z, hist4h, hist4j, hist4k, hist4m
kap=int(sys.argv[1])
TOTAL_FAILED=[0]
def reset():
    TOTAL_FAILED[0]+=X.STATS['failed']                       # failures of every stage are accumulated (audit point G2)
    for key in X.STATS: X.STATS[key]=0 if key!='worst' else None
def st(): return "certified %d, LP-feasible %d, failed %d"%(X.STATS['certified'],X.STATS['feasible'],X.STATS['failed'])
histlp.linprog=X.exact_linprog; reset(); al=[]
for k in range(2*kap+1,4*kap-4):
    for m in range(kap+1,k):
        if 2*k>3*m-3: continue
        for r in range(kap,m):
            if histlp.run(kap,k,m,r): al.append((k,m))
pairs=sorted(set(al))
print("kappa=%d histlp: %s; feasible pairs %d"%(kap,st(),len(pairs)),flush=True)
reset(); bad2=X.run('hist4z',kap,pairs); print("hist4z: %s; alive %s"%(st(),bad2),flush=True)
reset(); bad=X.run('hist4c',kap,pairs); print("hist4c: %s; alive profiles %d"%(st(),len(bad)),flush=True)
for mod in (hist4h,hist4j,hist4k,hist4m): mod.linprog=X.exact_linprog
reset(); subs=[]
for (k,m,q,t) in bad:
    e=k-m+1; rho=m-1-q-t; nr=m-q-t
    for h in range(1,min(t,nr)+1):
        for l in range(1,e+1):
            if l>rho: continue
            if hist4h.feasible_hl(kap,k,m,q,t,h,l,0): subs.append((k,m,q,t,h,l))
print("hist4h: %s; alive sub-cases %d"%(st(),len(subs)),flush=True)
reset(); subs2=[]
for (k,m,q,t,h,l) in subs:
    for tau in range(kap,m-1):
        if hist4j.feasible_hl(kap,k,m,q,t,h,l,0,tau): subs2.append((k,m,q,t,h,l,tau))
print("hist4j (dummy closure): %s; alive (sub-case, tau) %d %s"%(st(),len(subs2),subs2),flush=True)
reset(); subs3=[]
for (k,m,q,t,h,l,tau) in subs2:
    idx=hist4k.feasible_hl(kap,k,m,q,t,h,l,0,tau,'count')
    if any(hist4k.feasible_hl(kap,k,m,q,t,h,l,0,tau,i) for i in idx): subs3.append((k,m,q,t,h,l,tau))
print("hist4k (refined closure): %s; alive (sub-case, tau) %d %s"%(st(),len(subs3),subs3),flush=True)
# last stage: closure partition with lo/hi typing, parameter r, anticode with u*, layered closure inequality (hist4m)
reset(); final=[]
for (k,m,q,t,h,l,tau) in subs3:
    for r in range(kap,tau+1):
        idx=hist4m.feasible_hl(kap,k,m,q,t,h,l,0,tau,r,'count')
        for pu in ('A','T','R','E'):
            ok=[i for i in idx if hist4m.feasible_hl(kap,k,m,q,t,h,l,0,tau,r,i,pu)]
            if ok: final.append((k,m,q,t,h,l,tau,r,pu,len(ok)))
print("hist4m (closure partition + layered inequality): %s; LP-feasible sub-cases at the end: %s; %s"%(st(),final,"COMPLETE: every programme certified infeasible" if (not final and X.STATS['failed']+TOTAL_FAILED[0]==0) else "NOT COMPLETE (failed certificates over all stages: %d)"%(X.STATS['failed']+TOTAL_FAILED[0])),flush=True)
