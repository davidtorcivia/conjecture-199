# conv.py: helpers: line format <-> graph6, canonical form via labelg
import sys, subprocess
def parse(line):
    t=line.split(); lab=t[0]; n=int(t[1]); m=int(t[2]); v=list(map(int,t[3:3+2*m])); E=[(v[2*i],v[2*i+1]) for i in range(m)]
    return lab,n,E
def g6(n,E):
    A=[[0]*n for _ in range(n)]
    for a,b in E: A[a][b]=A[b][a]=1
    bits=[A[i][j] for j in range(1,n) for i in range(j)]
    while len(bits)%6: bits.append(0)
    s=chr(n+63) if n<=62 else chr(126)+chr(63+(n>>12))+chr(63+((n>>6)&63))+chr(63+(n&63))
    for t in range(0,len(bits),6):
        v=0
        for b in bits[t:t+6]: v=v*2+b
        s+=chr(v+63)
    return s
def from_g6(s):
    s=s.strip(); n=ord(s[0])-63; data=[ord(c)-63 for c in s[1:]]; E=[]; bit=0
    for j in range(1,n):
        for i in range(j):
            if (data[bit//6]>>(5-bit%6))&1: E.append((i,j))
            bit+=1
    return n,E
def canon(g6list):
    p=subprocess.run(["/opt/homebrew/bin/labelg","-q"],input="\n".join(g6list)+"\n",capture_output=True,text=True)
    return p.stdout.split()
def fmt(lab,n,E): return "%s %d %d %s"%(lab,n,len(E)," ".join("%d %d"%e for e in E))
if __name__=="__main__":
    # filter stdin lines to one representative per isomorphism class
    seen={}; 
    lines=[l for l in sys.stdin if l.strip()]
    gs=[g6(*parse(l)[1:]) for l in lines]
    cs=canon(gs)
    for l,c in zip(lines,cs):
        if c not in seen: seen[c]=l; sys.stdout.write(l)
    sys.stderr.write("%d graphs, %d isomorphism classes\n"%(len(lines),len(seen)))
