# Weighted piece inequality: G connected, k >= 1, tree(G) <= k+2, S any set, P_1..P_N pairwise anticomplete connected sets in G-S:
#       sum_i min(|N_S(P_i)|, k)  <=  k|S| + B(k)          (claimed: B = 2k-1 always;  B = 2k-3 for k >= 5)
# Exhaustive: report, for each k = tree-2, the largest value of  sum_i min(|N_S(P_i)|,k) - k|S|  over all graphs, S, families.
import sys, subprocess
exec(open('piece_check.py').read().split("def analyse")[0].replace("n=int(sys.argv[1]); resmod=sys.argv[2] if len(sys.argv)>2 else None",""))
n=int(sys.argv[1]); resmod=sys.argv[2] if len(sys.argv)>2 else None
def analyse(n,adj):
    full=(1<<n)-1
    nb=[0]*(1<<n); con=[False]*(1<<n); ne=[0]*(1<<n)
    for m in range(1,1<<n):
        low=m&-m; v=low.bit_length()-1; r=m^low
        nb[m]=nb[r]|adj[v]; ne[m]=ne[r]+pc(adj[v]&r)
        seen=low; fr=low
        while fr:
            v=(fr&-fr).bit_length()-1; fr&=fr-1
            x=adj[v]&m&~seen; seen|=x; fr|=x
        con[m]=(seen==m)
    t=max(pc(m) for m in range(1,1<<n) if con[m] and ne[m]==pc(m)-1)
    k=t-2
    if k<1: return t,None
    worst=-10**9; wit=None
    for S in range(1,1<<n):
        R=full&~S; s=pc(S)
        cand=[]; P=R
        while P:
            if con[P]:
                w=min(pc(nb[P]&S),k)
                if w>0: cand.append((P,w))
            P=(P-1)&R
        # keep, for each piece, only those not dominated by a sub-piece of at least the same weight
        cand=[(P,w) for (P,w) in cand if not any(Q!=P and Q&P==Q and w2>=w for (Q,w2) in cand)]
        cand.sort(key=lambda t:-t[1])
        best=0
        suffix=[0]*(len(cand)+1)
        def go(i,used,val,left):
            nonlocal best
            if val>best: best=val
            if i==len(cand): return
            # bound: each remaining free vertex can be in at most one piece, weight <= k
            if val+k*pc(left)<=best: return
            for j in range(i,len(cand)):
                P,w=cand[j]
                if P&used: continue
                blk=P|nb[P]
                go(j+1,used|blk,val+w,left&~blk)
        go(0,0,0,R)
        if best-k*s>worst: worst=best-k*s; wit=(S,)
    return t,(k,worst,wit)
cmd=["/opt/homebrew/bin/geng","-cq",str(n)]+([resmod] if resmod else [])
mx={}
def B(k): return (2*k*k+k)//(k+2) if k%2==0 else (2*k*k+k+1)//(k+3)
for line in subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line); t,res=analyse(nn,adj)
    if res is None: continue
    k,w,wit=res
    if k not in mx or w>mx[k][0]: mx[k]=(w,line.strip(),wit)
for k in sorted(mx): print("n=%d k=%d: max of sum min(|N_S(P)|,k) - k|S| = %d  (proved bound B(k) = %d; example %s) %s"%(n,k,mx[k][0],B(k),mx[k][1:],"OK" if mx[k][0]<=B(k) else "VIOLATION"),flush=True)
