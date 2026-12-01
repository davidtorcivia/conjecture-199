import sys
def dec(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        v=ord(c)-63; bits+=[(v>>(5-i))&1 for i in range(6)]
    adj={i:set() for i in range(n)}; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k+=1
    return n,adj
for s in sys.argv[1:]:
    n,adj=dec(s); print(s,n)
    for v in range(n): print("  ",v,sorted(adj[v]))
    # complement edges
    print("  non-edges:",[(i,j) for i in range(n) for j in range(i+1,n) if j not in adj[i]])
