# Non-traceable graphs with NO counting obstruction: 2-connected, not traceable, yet delta*(S,T) >= -2 for all disjoint S, T (NC* holds).
# These are the "pure merging" failures.  Report tree - kappa for each.
import sys, subprocess, itertools, random
src=open('nearmiss.py').read().split("cmd=[")[0]
exec(src.replace("n=int(sys.argv[1]); resmod=sys.argv[2] if len(sys.argv)>2 else None; maxgap=int(sys.argv[3]) if len(sys.argv)>3 else 3",""))
n=int(sys.argv[1]); resmod=sys.argv[2] if len(sys.argv)>2 else None; flags=sys.argv[3] if len(sys.argv)>3 else "-Cq"
def quick_path(adj,n,tries=6):
    for t in range(tries):
        v=random.randrange(n); used=1<<v; cur=v; cnt=1
        while True:
            nb=adj[cur]&~used
            if not nb: break
            best=None; bd=99; x=nb
            while x:
                w=(x&-x).bit_length()-1; x&=x-1
                d=pc(adj[w]&~used)
                if d<bd or (d==bd and random.random()<0.5): bd=d; best=w
            used|=1<<best; cur=best; cnt+=1
        if cnt==n: return True
    return False
def ncstar(adj,n):
    full=(1<<n)-1
    for S in range(1<<n):
        R=full&~S; s2=2*pc(S)
        T=R
        while True:
            rest=R&~T
            d=s2-2*pc(T)
            t=T
            while t:
                v=(t&-t).bit_length()-1; t&=t-1; d+=pc(adj[v]&~S)
            mm=rest
            while mm and d>=-2-2*n:
                seen=mm&-mm; fr=seen; k=0
                while fr:
                    v=(fr&-fr).bit_length()-1; fr&=fr-1
                    k+=pc(adj[v]&T)
                    x=adj[v]&mm&~seen; seen|=x; fr|=x
                mm&=~seen
                d-= (k&1) + (2 if k==0 else 0)
            if d<-2 and not (T==0 and S==full): return (S,T,d)
            if T==0: break
            T=(T-1)&R
    return None
random.seed(5)
cmd=["/opt/homebrew/bin/geng",flags,str(n)]+([resmod] if resmod else [])
tot=0; nont=0; hits=0; best=None
for line in subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line); tot+=1
    if quick_path(adj,nn) or traceable(adj,nn): continue
    nont+=1
    if ncstar(adj,nn) is not None: continue
    k=kappa(adj,nn); t=tree(adj,nn); hits+=1
    if best is None or t-k<best: best=t-k
    print("PURE",line.strip(),"kappa",k,"tree",t,"tree-kappa",t-k,flush=True)
print("n=%d %s %s: graphs %d, non-traceable %d, of which with no counting obstruction %d; smallest tree-kappa among them: %s"%(n,flags,resmod or "",tot,nont,hits,best),flush=True)
