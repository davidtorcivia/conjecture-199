# Sanity check: for any graph G and any vertex x, the graph G*x = (G - x) + clique on N(x)
# has largest induced tree no bigger than G's.
import random, itertools
def tree(n,adj,verts):
    best=0
    vs=list(verts)
    for r in range(len(vs),0,-1):
        if r<=best: break
        for combo in itertools.combinations(vs,r):
            e=sum(1 for a,b in itertools.combinations(combo,2) if adj[a]>>b&1)
            if e!=r-1: continue
            seen={combo[0]}; fr=[combo[0]]
            while fr:
                v=fr.pop()
                for w in combo:
                    if w not in seen and adj[v]>>w&1: seen.add(w); fr.append(w)
            if len(seen)==r: best=r; break
    return best
random.seed(7); bad=0; tested=0
for trial in range(1500):
    n=random.randint(5,9); p=random.choice([0.25,0.4,0.55,0.7])
    adj=[0]*n
    for a,b in itertools.combinations(range(n),2):
        if random.random()<p: adj[a]|=1<<b; adj[b]|=1<<a
    t0=tree(n,adj,range(n))
    for x in range(n):
        nb=[v for v in range(n) if adj[x]>>v&1]
        a2=adj[:]
        for a,b in itertools.combinations(nb,2): a2[a]|=1<<b; a2[b]|=1<<a
        for v in range(n): a2[v]&=~(1<<x)
        a2[x]=0
        t1=tree(n,a2,[v for v in range(n) if v!=x])
        tested+=1
        if t1>t0: bad+=1; print("VIOLATION",n,adj,x,t0,t1)
print("vertex-graph pairs tested:",tested,"violations:",bad)
