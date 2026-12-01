// gap.c: for each connected triangle-free NON-bipartite graph: compute tree - alpha; histogram by (delta, gap); print graphs with gap <= thr
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int n; static unsigned adj[32];
static int conn(unsigned S){ if(!S) return 1; unsigned seen=S&-S, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[v]&S&~seen; seen|=nw; fr|=nw; } return seen==S; }
int main(int argc,char**argv){
  char line[256]; long tot=0; int thr=argc>1?atoi(argv[1]):0; int keepbip=argc>2?atoi(argv[2]):0; static long hist[16][40]; 
  while(fgets(line,sizeof line,stdin)){
    n=line[0]-63; int i,j,bit=0; const char*p=line+1; memset(adj,0,sizeof adj);
    for(j=1;j<n;j++) for(i=0;i<j;i++){ int c=p[bit/6]-63; if((c>>(5-bit%6))&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++; }
    int dmin=99,dmax=0; for(i=0;i<n;i++){int d=__builtin_popcount(adj[i]); if(d<dmin)dmin=d; if(d>dmax)dmax=d;}
    int bip=1;
    { int col[32]; for(i=0;i<n;i++) col[i]=-1; int st[32],sp=0; col[0]=0; st[sp++]=0; while(sp&&bip){int v=st[--sp]; unsigned a=adj[v]; while(a){int w=__builtin_ctz(a); a&=a-1; if(col[w]<0){col[w]=1-col[v]; st[sp++]=w;} else if(col[w]==col[v]) bip=0;}} }
    if(bip!=keepbip) continue; tot++;
    unsigned full=(1u<<n)-1,S; int tree=0,alpha=0;
    for(S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz<=tree && sz<=alpha) continue;
      int e=0; unsigned T=S; while(T){int v=__builtin_ctz(T); T&=T-1; e+=__builtin_popcount(adj[v]&S);} e/=2;
      if(e==0){ if(sz>alpha) alpha=sz; }
      if(e==sz-1 && sz>tree && conn(S)){ tree=sz; } }
    int gap=tree-alpha; hist[dmin][gap+20]++;
    if(gap<=thr){ line[strcspn(line,"\n")]=0; printf("n=%d d=%d D=%d alpha=%d tree=%d gap=%d %s\n",n,dmin,dmax,alpha,tree,gap,line);} 
  }
  fprintf(stderr,"total %ld\n",tot); for(int d=0;d<16;d++) for(int g=0;g<40;g++) if(hist[d][g]) fprintf(stderr,"delta=%d gap=%d count=%ld\n",d,g-20,hist[d][g]);
  return 0;
}
