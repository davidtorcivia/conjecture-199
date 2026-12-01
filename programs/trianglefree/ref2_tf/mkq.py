import sys
sys.path.insert(0,'.')
from named import g6
E=[(x,y) for x in range(16) for y in range(x+1,16) if (x^y) in (1,2,4,8,15)]
def blow(n,E,t): return n*t,[(u*t+i,v*t+j) for u,v in E for i in range(t) for j in range(t)]
n,BE=blow(16,E,4)
# delete vertex 0, relabel
m=[v for v in range(n) if v!=0]; idx={v:i for i,v in enumerate(m)}
print(g6(n-1,[(idx[a],idx[b]) for a,b in BE if a!=0 and b!=0]))
n3,E3=blow(16,E,3); print(g6(n3,E3))
