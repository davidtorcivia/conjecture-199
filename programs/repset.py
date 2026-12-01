# Is the set of "repeat vertices" a barrier?   Rep(G) := { x : duplicating x (adding a true twin) lowers the path cover number }.
# (Analogue of the Gallai-Edmonds set A for matchings: the vertices whose duplication helps.)
# For every non-traceable connected graph on n vertices compare  c(G - Rep) - |Rep|  with pc(G).
import sys, subprocess, itertools
from collections import Counter
src=open('slacktab.py').read()
exec(src[:src.rindex("cmd=[")])
n=int(sys.argv[1]); flags=sys.argv[2] if len(sys.argv)>2 else "-cq"
def ncomp(adj,n,mask):
    c=0
    while mask:
        seen=mask&-mask; fr=seen
        while fr:
            v=(fr&-fr).bit_length()-1; fr&=fr-1
            x=adj[v]&mask&~seen; seen|=x; fr|=x
        c+=1; mask&=~seen
    return c
cnt=Counter(); ex={}
for line in subprocess.Popen(["/opt/homebrew/bin/geng",flags,str(n)],stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line)
    if traceable(adj,nn): continue
    p=pathcover(adj,nn); rep=0
    for x in range(nn):
        a2=[a|((1<<nn) if (a>>x&1) else 0) for a in adj]; a2[x]|=1<<nn; a2.append(adj[x]|1<<x)
        if pathcover(a2,nn+1)<p: rep|=1<<x
    full=(1<<nn)-1; k=kappa(adj,nn)
    val=ncomp(adj,nn,full&~rep)-pc(rep) if rep!=full else -nn
    key=("kappa>=2" if k>=2 else "kappa=1", "Rep is an exact barrier: c(G-Rep)-|Rep| = pc" if val==p else ("Rep empty" if rep==0 else "NOT a barrier: c(G-Rep)-|Rep| = %d, pc = %d"%(val,p)))
    cnt[key]+=1
    if key not in ex: ex[key]=(line.strip(),[v for v in range(nn) if rep>>v&1])
print("n=%d %s:"%(n,flags))
for key in sorted(cnt): print("   ",key,cnt[key],ex[key])
