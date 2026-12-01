# named.py: blow-ups of named triangle-free graphs, line format
import sys, itertools
from gen import line, blow
def clebsch():
    # folded 5-cube: vertices 0..15 (4 bits), adjacent if xor is a unit vector or 1111
    return 16,[(a,b) for a in range(16) for b in range(a+1,16) if (a^b) in (1,2,4,8,15)]
def petersen():
    V=list(itertools.combinations(range(5),2)); return 10,[(i,j) for i in range(10) for j in range(i+1,10) if not set(V[i])&set(V[j])]
def kneser(nn,kk):
    V=list(itertools.combinations(range(nn),kk)); N=len(V); return N,[(i,j) for i in range(N) for j in range(i+1,N) if not set(V[i])&set(V[j])]
def grotzsch():
    E=[(i,(i+1)%5) for i in range(5)]+[(5+i,(i+1)%5) for i in range(5)]+[(5+i,(i-1)%5) for i in range(5)]+[(10,5+i) for i in range(5)]
    return 11,E
def folded(d):
    N=1<<(d-1); full=N-1; return N,[(a,b) for a in range(N) for b in range(a+1,N) if bin(a^b).count('1')==1 or (a^b)==full]
def mobius_kantor():
    return 16,[(i,(i+1)%8) for i in range(8)]+[(i,8+i) for i in range(8)]+[(8+i,8+(i+3)%8) for i in range(8)]
def cube(d):
    N=1<<d; return N,[(a,a^(1<<i)) for a in range(N) for i in range(d) if a<a^(1<<i)]
def halfgraphlike(): pass
G={'Clebsch':clebsch(),'Petersen':petersen(),'K7_3':kneser(7,3),'K8_3':kneser(8,3),'Grotzsch':grotzsch(),'Folded6':folded(6),'Folded7':folded(7),'MobKan':mobius_kantor()}
for name,(n,E) in G.items():
    for t in range(1,5):
        if n*t>128: continue
        n2,E2=blow(n,E,t); print(line("%s_x%d"%(name,t),n2,E2))
