# For every connected graph on n vertices: pc = path cover number, sc = max(c(G-S)-|S|), j = tree - kappa - 1.
# Table of (pc - max(1,sc),  j - pc):  how far is the path cover number above the scattering bound, and how much slack is left.
import sys, subprocess, itertools
from collections import Counter
exec(open('slackfam.py').read().split("cmd=[")[0])
def sc(adj,n):
    full=(1<<n)-1; best=-n
    for S in range(1,full):
        m=full&~S; c=0; mm=m
        while mm:
            seen=mm&-mm; fr=seen
            while fr:
                v=(fr&-fr).bit_length()-1; fr&=fr-1
                x=adj[v]&mm&~seen; seen|=x; fr|=x
            c+=1; mm&=~seen
        if c>=2: best=max(best,c-pc(S))
    return best
cmd=["/opt/homebrew/bin/geng","-cq",str(n)]
tab=Counter(); ex={}
for line in subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line)
    p=pathcover(adj,nn)
    if p==1: continue
    k=kappa(adj,nn); t=tree(adj,nn); s=sc(adj,nn); key=(p-max(1,s),t-k-1-p,k)
    tab[key]+=1
    if key not in ex: ex[key]=line.strip()
print("n=%d non-traceable connected graphs; key = (pc - max(1,sc), slack (tree-kappa-1) - pc, kappa): count"%n)
for key in sorted(tab): print("  ",key,tab[key],ex[key])
