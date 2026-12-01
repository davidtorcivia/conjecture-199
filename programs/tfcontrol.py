# Control family for auditing any proof of "triangle-free, non-bipartite, tree <= kappa+2 => alpha <= kappa+1":
# B_kappa = K_{kappa+2,kappa+2} minus a Hamilton cycle is bipartite, triangle-free; check kappa, alpha, tree.
import sys
exec(open('tfnamed.py').read().split("def andrasfai")[0])
for kap in (3,4,5,6):
    m=kap+2; n=2*m
    non=set()
    for i in range(m): non.add((i,m+i)); non.add((i,m+(i+1)%m))
    edges=[(a,m+b) for a in range(m) for b in range(m) if (a,m+b) not in non]
    k,al,tr=stats(n,edges)
    print("K_{%d,%d} minus a Hamilton cycle: n=%d kappa=%d alpha=%d tree=%d  %s" % (m,m,n,k,al,tr,"in class, alpha = kappa+%d"%(al-k) if tr<=k+2 else "NOT in class"), flush=True)
