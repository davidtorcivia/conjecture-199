# Sanity test of the theorem Neon quotes from memory (Amar-Brandt-Brito-Ordaz 1998), which I could not confirm online:
#   balanced bipartite H = (X,Y), |X| = |Y| = n, min degree >= 3, and |N(S)| >= n+2 for every balanced independent 4-set
#   S = {x1,x2,y1,y2} (no edges between the x's and the y's)   ==>   H Hamiltonian.
# Exhaustive for n = 4, random for n = 5, 6, 7.  A counterexample would show the statement is mis-remembered.
import sys, random, itertools
def pc(x): return bin(x).count("1")
def ham(rowsX,n):
    # rowsX[x] = bitmask of Y-neighbours.  Hamiltonian cycle in the bipartite graph: DP over (set of used Y, current Y) with X order free
    # simple DFS
    Y=[0]*n
    for x in range(n):
        for y in range(n):
            if rowsX[x]>>y&1: Y[y]|=1<<x
    full=(1<<n)-1
    # start at x0 = 0; path x0 - y - x - y ... ; state (usedX, usedY, current x)
    seen=set()
    stack=[(1,0,0)]
    while stack:
        ux,uy,x=stack.pop()
        if (ux,uy,x) in seen: continue
        seen.add((ux,uy,x))
        ys=rowsX[x]&~uy
        while ys:
            y=(ys&-ys).bit_length()-1; ys&=ys-1
            if ux==full and uy|1<<y==full:
                if Y[y]&1: return True
                continue
            xs=Y[y]&~ux
            while xs:
                x2=(xs&-xs).bit_length()-1; xs&=xs-1
                stack.append((ux|1<<x2,uy|1<<y,x2))
    return False
def cond(rowsX,n):
    Y=[0]*n
    for x in range(n):
        for y in range(n):
            if rowsX[x]>>y&1: Y[y]|=1<<x
    if min(pc(r) for r in rowsX)<3 or min(pc(c) for c in Y)<3: return None
    for x1,x2 in itertools.combinations(range(n),2):
        for y1,y2 in itertools.combinations(range(n),2):
            if (rowsX[x1]|rowsX[x2])&((1<<y1)|(1<<y2)): continue
            if pc(rowsX[x1]|rowsX[x2])+pc(Y[y1]|Y[y2])<n+2: return False
    return True
random.seed(7); tested=0; bad=0
for rows in itertools.product(range(1,16),repeat=4):
    if any(rows[i]>rows[i+1] for i in range(3)): continue
    c=cond(list(rows),4)
    if c:
        tested+=1
        if not ham(list(rows),4): bad+=1; print("COUNTEREXAMPLE n=4",rows)
for n,trials,p in ((5,60000,0.6),(6,40000,0.55),(7,15000,0.5),(7,15000,0.6)):
    for _ in range(trials):
        rows=[sum(1<<y for y in range(n) if random.random()<p) for x in range(n)]
        c=cond(rows,n)
        if c:
            tested+=1
            if not ham(rows,n): bad+=1; print("COUNTEREXAMPLE n=%d"%n,rows)
print("graphs satisfying the quoted hypothesis: %d; non-Hamiltonian among them: %d"%(tested,bad))
