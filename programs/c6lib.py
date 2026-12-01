import itertools
def tree6(n,adj):
    for combo in itertools.combinations(range(n),6):
        e=0
        for a,b in itertools.combinations(combo,2):
            if adj[a]>>b&1: e+=1
        if e!=5: continue
        seen={combo[0]}; fr=[combo[0]]
        while fr:
            v=fr.pop()
            for w in combo:
                if w not in seen and adj[v]>>w&1: seen.add(w); fr.append(w)
        if len(seen)==6: return True
    return False
def build(masks,redges=()):
    """C6 on 0..5, extra vertices 6.. with given neighbour sets on the cycle, redges = pairs of extra indices (0-based) that are adjacent"""
    n=6+len(masks); adj=[0]*n
    def add(a,b): adj[a]|=1<<b; adj[b]|=1<<a
    for i in range(6): add(i,(i+1)%6)
    for k,m in enumerate(masks):
        for v in m: add(6+k,v)
    for a,b in redges: add(6+a,6+b)
    return n,adj
def bad(masks,redges=()):
    n,adj=build(masks,redges); return tree6(n,adj)
ALL=[tuple(v for v in range(6) if m>>v&1) for m in range(64)]
OK1=[m for m in ALL if not bad([m])]
