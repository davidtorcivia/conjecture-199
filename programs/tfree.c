// Triangle-free graphs from geng -t -c: keep non-bipartite ones with tree(G) <= kappa(G)+2, kappa >= 3; print kappa, alpha, tree, n.
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int n; static unsigned adj[32];
static int conn(unsigned S){ if(!S) return 1; unsigned seen=S&-S, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[v]&S&~seen; seen|=nw; fr|=nw; } return seen==S; }
int main(int argc,char**argv){
  char line[256]; long tot=0,kept=0; int minkap=argc>1?atoi(argv[1]):3;
  while(fgets(line,sizeof line,stdin)){
    n=line[0]-63; int i,j,bit=0; const char*p=line+1; memset(adj,0,sizeof adj);
    for(j=1;j<n;j++) for(i=0;i<j;i++){ int c=p[bit/6]-63; if((c>>(5-bit%6))&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++; }
    tot++;
    int dmin=99,dmax=0; for(i=0;i<n;i++){int d=__builtin_popcount(adj[i]); if(d<dmin)dmin=d; if(d>dmax)dmax=d;}
    if(dmin<minkap || dmax>dmin+1) continue;
    // bipartite?
    { int col[32]; for(i=0;i<n;i++) col[i]=-1; int st[32],sp=0,bip=1; col[0]=0; st[sp++]=0; while(sp&&bip){int v=st[--sp]; unsigned a=adj[v]; while(a){int w=__builtin_ctz(a); a&=a-1; if(col[w]<0){col[w]=1-col[v]; st[sp++]=w;} else if(col[w]==col[v]) bip=0;}} if(bip) continue; }
    unsigned full=(1u<<n)-1,S; int tree=0,alpha=0;
    unsigned ecount; int ok=1;
    for(S=1;S<=full&&ok;S++){ int sz=__builtin_popcount(S); if(sz<=tree && sz<=alpha) continue;
      int e=0; unsigned T=S; while(T){int v=__builtin_ctz(T); T&=T-1; e+=__builtin_popcount(adj[v]&S);} e/=2;
      if(e==0){ if(sz>alpha) alpha=sz; }
      if(e==sz-1 && sz>tree && conn(S)){ tree=sz; if(tree>dmin+2) ok=0; } }
    if(!ok) continue;
    // connectivity: smallest separating set
    int kap=dmin; for(S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz>=kap||sz>=n-1) continue; if(!conn(full&~S)) kap=sz; }
    if(kap<minkap || tree>kap+2) continue;
    kept++; printf("n=%d kappa=%d alpha=%d tree=%d degs %d..%d %s  %s",n,kap,alpha,tree,dmin,dmax,alpha>=kap+2?"ALPHA>=KAPPA+2":"", line);
  }
  fprintf(stderr,"graphs read %ld, kept %ld\n",tot,kept); return 0;
}
