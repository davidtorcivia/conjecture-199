// kappa_brute.c: brute-force vertex connectivity lower bound: check that no vertex subset of size <= s disconnects the graph (n<=32). edge list on stdin.
#include <stdio.h>
#include <stdlib.h>
static int n; static unsigned adj[32];
static int conn(unsigned S){ unsigned seen=S&-S, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[v]&S&~seen; seen|=nw; fr|=nw; } return seen==S; }
int main(int argc,char**argv){ int smax=atoi(argv[1]); if(scanf("%d",&n)!=1) return 1; int a,b; while(scanf("%d %d",&a,&b)==2){ adj[a]|=1u<<b; adj[b]|=1u<<a; }
  unsigned full=(1u<<n)-1; long tot=0,bad=0;
  for(int s=0;s<=smax;s++){ if(s==0){ tot++; if(!conn(full)) bad++; continue; }
    unsigned S=(1u<<s)-1, lim=1u<<n; while(S<lim){ tot++; if(!conn(full&~S)){ bad++; if(bad<3){ printf("separator:"); unsigned T=S; while(T){int v=__builtin_ctz(T); T&=T-1; printf(" %d",v);} printf("\n"); } } unsigned c=S&-S, r=S+c; S=(((r^S)>>2)/c)|r; } }
  printf("n=%d: %ld subsets of size <= %d removed, %ld disconnect the graph\n",n,tot,smax,bad); return 0; }
