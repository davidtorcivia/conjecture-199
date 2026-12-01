import itertools
def tree_ok(n,adj,limit=5):
    # True if no induced tree on limit+1 vertices
    k=limit+1
    for combo in itertools.combinations(range(n),k):
        e=0
        for a,b in itertools.combinations(combo,2):
            if adj[a]>>b&1: e+=1
        if e!=k-1: continue
        seen={combo[0]}; fr=[combo[0]]
        while fr:
            v=fr.pop()
            for w in combo:
                if w not in seen and adj[v]>>w&1: seen.add(w); fr.append(w)
        if len(seen)==k: return False
    return True
def build(n,E):
    adj=[0]*n
    for a,b in E: adj[a]|=1<<b; adj[b]|=1<<a
    return adj
# H7: x0=0; b1,b2,b3=1,2,3; c1,c2,c3=4,5,6
E7=[(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6)]
assert tree_ok(7,build(7,E7)), "H7 itself has a 6-tree"
good=[]
for mask in range(1<<7):
    if not mask>>4&1 or mask&1: continue     # z ~ c1, z !~ x0
    E=E7+[(7,v) for v in range(7) if mask>>v&1]
    if tree_ok(8,build(8,E)): good.append(sorted(v for v in range(7) if mask>>v&1))
print("W-H7 allowed neighbourhoods of z (x0=0,b=1..3,c=4..6):",good)
# H9: x0=0; b1..b4=1..4; c1..c4=5..8
E9=[(0,1),(0,2),(0,3),(0,4),(1,2),(3,4),(1,5),(2,6),(3,7),(4,8)]
assert tree_ok(9,build(9,E9)), "H9 itself has a 6-tree"
c1=[]; 
for mask in range(1<<9):
    if not mask>>5&1 or mask&1: continue
    E=E9+[(9,v) for v in range(9) if mask>>v&1]
    if tree_ok(10,build(10,E)): c1.append(sorted(v for v in range(9) if mask>>v&1))
print("W-H9 claim 1 allowed neighbourhoods of z (x0=0,b=1..4,c=5..8):",c1)
c2=[]
for mask in range(1<<9):
    if not (mask&1 and mask>>5&1 and mask>>7&1): continue    # w ~ x0, c1, c3
    E=E9+[(9,v) for v in range(9) if mask>>v&1]
    if tree_ok(10,build(10,E)): c2.append(mask)
print("W-H9 claim 2 survivors (should be none):",c2)
c3=[]
for mask in range(1<<10):       # w adjacent to x0 and z1 (vertex 9), not c1
    if not (mask&1 and mask>>9&1) or mask>>5&1: continue
    E=E9+[(9,1),(9,5)]+[(10,v) for v in range(10) if mask>>v&1]
    if tree_ok(11,build(11,E)): c3.append(mask)
print("W-H9 claim 3 survivors (should be none):",c3)
# induction step: z1 with N={b1,c1}; w ~ z1, w !~ x0: allowed neighbourhoods of w in H9
c4=[]
for mask in range(1<<10):
    if not mask>>9&1 or mask&1: continue
    E=E9+[(9,1),(9,5)]+[(10,v) for v in range(10) if mask>>v&1]
    if tree_ok(11,build(11,E)): c4.append(sorted(v for v in range(10) if mask>>v&1))
print("induction step allowed neighbourhoods of w (9=z1):",c4)
