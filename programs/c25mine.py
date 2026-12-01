# Build C_25(+-2,+-3,+-7,+-8) from its definition, independently of the agent's files; write graph6; check basic facts in Python.
n=25; S={2,3,7,8}; S|={n-s for s in S}
adj=[[1 if (j-i)%n in S else 0 for j in range(n)] for i in range(n)]
bits=[]
for j in range(1,n):
    for i in range(j): bits.append(adj[i][j])
while len(bits)%6: bits.append(0)
g6=chr(n+63)+"".join(chr(63+int("".join(map(str,bits[k:k+6])),2)) for k in range(0,len(bits),6))
open("c25mine.g6","w").write(g6+"\n"); print(g6)
tri=any(adj[a][b] and adj[b][c] and adj[a][c] for a in range(n) for b in range(a) for c in range(b)); print("triangle:",tri)
print("degrees:",set(sum(r) for r in adj))
print("V0 u V1 independent:", not any(adj[a][b] for a in range(n) for b in range(n) if a%5 in (0,1) and b%5 in (0,1)))
ham=[(2*i)%n for i in range(n)]; print("x -> x+2 Hamiltonian cycle:", len(set(ham))==n and all(adj[ham[i]][ham[(i+1)%n]] for i in range(n)))
# C5[5] minus the cycle x -> x+12 ?
c55=[[1 if (j-i)%5 in (2,3) else 0 for j in range(n)] for i in range(n)]
diff=[(i,j) for i in range(n) for j in range(i) if c55[i][j]!=adj[i][j]]
print("edges of C5[5] not in G:",len(diff),"all of difference +-12:",all((i-j)%n in (12,13) for i,j in diff))
