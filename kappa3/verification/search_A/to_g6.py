import sys
def g6(n, adj):
    bits=[]
    for j in range(1,n):
        for i in range(j): bits.append(1 if j in adj[i] else 0)
    while len(bits)%6: bits.append(0)
    s=chr(n+63)
    for k in range(0,len(bits),6):
        v=0
        for b in bits[k:k+6]: v=v*2+b
        s+=chr(v+63)
    return s
lines=[l for l in open(sys.argv[1]) if l.strip() and l.strip()[0].isdigit()]
adj={}
for l in lines:
    v,rest=l.split(':'); adj[int(v)]=set(map(int,rest.split()))
print(g6(len(adj),adj))
