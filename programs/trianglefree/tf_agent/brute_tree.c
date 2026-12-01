// brute_tree.c: independent brute force: enumerate ALL s-subsets of an n-vertex graph (n<=32) given as edge list on stdin ("n" then pairs),
// count subsets inducing a tree (connected, s-1 edges).
#include <stdio.h>
#include <stdlib.h>
static int n; static unsigned adj[32];
int main(int argc,char**argv){ int s=atoi(argv[1]); if(scanf("%d",&n)!=1) return 1; int a,b; long m=0; while(scanf("%d %d",&a,&b)==2){ adj[a]|=1u<<b; adj[b]|=1u<<a; m++; }
  long cnt=0,tot=0; unsigned S=(1u<<s)-1, lim=1u<<n;
  while(S<lim){ tot++;
    int e=0; unsigned T=S; while(T){int v=__builtin_ctz(T); T&=T-1; e+=__builtin_popcount(adj[v]&S);} 
    if(e==2*(s-1)){ unsigned seen=S&-S, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[v]&S&~seen; seen|=nw; fr|=nw;} if(seen==S){ if(cnt<3){ printf("tree:"); T=S; while(T){int v=__builtin_ctz(T); T&=T-1; printf(" %d",v);} printf("\n"); } cnt++; } }
    unsigned c=S&-S, r=S+c; S=(((r^S)>>2)/c)|r; }
  printf("n=%d edges=%ld: %ld subsets of size %d examined, %ld induce a tree\n",n,m,tot,s,cnt); return 0; }
