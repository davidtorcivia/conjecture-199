# Last stage (hist4m: closure partition + layered closure inequality) with exact certificates (exactcert2), for given sub-cases.
# usage: exactcert_last.py kappa k,m,q,t,h,l,tau r pu
import sys
import exactcert2 as X
import hist4m
hist4m.linprog=X.exact_linprog
kap=int(sys.argv[1]); k,m,q,t,h,l,tau=[int(v) for v in sys.argv[2].split(',')]; r=int(sys.argv[3]); pu=sys.argv[4]
idx=hist4m.feasible_hl(kap,k,m,q,t,h,l,0,tau,r,'count')
for key in X.STATS: X.STATS[key]=0 if key!='worst' else None
alive=[i for i in idx if hist4m.feasible_hl(kap,k,m,q,t,h,l,0,tau,r,i,pu)]
print("kappa=%d sub-case %s r=%d pu=%s: x* types %d; certified %d, LP-feasible %d, failed %d; alive %s; least negative certificate value %s"%(kap,sys.argv[2],r,pu,len(idx),X.STATS['certified'],X.STATS['feasible'],X.STATS['failed'],alive,X.STATS['worst']),flush=True)
