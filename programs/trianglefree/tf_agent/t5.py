from lib import *
import glob, collections
def all_trees(adj,size):
    n=len(adj); res=set()
    def rec(T,once,twice,excl,sz):
        if sz==size: res.add(T); return
        cand=once&~twice&~T&~excl; ex=excl
        for v in bits(cand):
            a=adj[v]; rec(T|(1<<v),once|a,twice|(once&a),ex,sz+1); ex|=1<<v
    ex0=0
    for r in range(n):
        rec(1<<r,adj[r],0,ex0,1); ex0|=1<<r
    return res
def ecc_in(adj,T):
    # returns (radius, centers, diameter) of induced tree T
    vs=list(bits(T)); ecc={}
    for s in vs:
        dist={s:0}; q=[s]
        for x in q:
            for y in bits(adj[x]&T):
                if y not in dist: dist[y]=dist[x]+1; q.append(y)
        ecc[s]=max(dist.values())
    r=min(ecc.values()); return r,[v for v in vs if ecc[v]==r],max(ecc.values())
for f in sorted(glob.glob('near_a_*.txt')):
    for line in open(f):
        g=line.split()[-1]; adj=g6_decode(g); n=len(adj); d=min(popc(a) for a in adj)
        trees=all_trees(adj,d+3)
        hist=collections.Counter()
        Is=max_indep_sets(adj)
        for T in trees:
            r,cs,dm=ecc_in(adj,T); hist[(r,dm)]+=1
        # spiders centred at I vertex for some max indep set? count radius2 trees whose centre lies in every/some I
        print(f,g,"d",d,"#maxI",len(Is),"trees(r,diam):",dict(hist))
