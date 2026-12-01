from lib import *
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
nb={0:[5,7,12],1:[8,9,13],2:[5,11,12],3:[8,9,13],4:[6,7,10],5:[0,2,6],6:[4,5,11,12],7:[0,4,11],8:[1,3,10],9:[1,3,10],10:[4,8,9,13],11:[2,6,7],12:[0,2,6],13:[1,3,10]}
adj=from_edges(14,[(a,b) for a in nb for b in nb[a]])
print("alpha",alpha(adj),"tree",tree_number(adj),"kappa",kappa(adj),"bip",is_bipartite(adj))
k=3
for T in sorted(all_trees(adj,k+3))[:12]:
    vs=list(bits(T)); print(vs,[(a,b) for a in vs for b in vs if a<b and adj[a]>>b&1])
