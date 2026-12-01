import sys, itertools
def g6(n, edges):
    bits=[]
    adj=set((min(a,b),max(a,b)) for a,b in edges)
    for j in range(1,n):
        for i in range(j):
            bits.append(1 if (i,j) in adj else 0)
    while len(bits)%6: bits.append(0)
    s=chr(n+63) if n<=62 else "~"+chr((n>>12)+63)+chr(((n>>6)&63)+63)+chr((n&63)+63)
    for k in range(0,len(bits),6):
        v=0
        for b in bits[k:k+6]: v=v*2+b
        s+=chr(v+63)
    return s
def circ(n,S):
    return n,[(i,(i+s)%n) for i in range(n) for s in S if (i+s)%n!=i]
def andr(k):
    n=3*k-1; return circ(n,[1+3*j for j in range(k)])
def blow(base,t):
    n,E=base
    return n*t,[(u*t+i,v*t+j) for u,v in E for i in range(t) for j in range(t)]
C5=circ(5,[1])
named={'And(3)':andr(3),'C5[2]':blow(C5,2),'And(4)':andr(4),'And(5)':andr(5),'C5[3]':blow(C5,3),'And(3)[2]':blow(andr(3),2),'And(6)':andr(6)}
for k,(n,E) in named.items(): print(k, g6(n,E))
