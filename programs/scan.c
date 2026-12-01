// scan.c: read graph6 (triangle-free connected from geng -t -c). args: mind slack [keepbip]
// keep graphs with delta>=mind and tree(G) <= delta+2+slack (delta-based!). print n delta Delta kappa alpha tree diam bip nbhdprop g6
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int n; static unsigned adj[32];
static int conn(unsigned S){ if(!S) return 1; unsigned seen=S&-S, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[v]&S&~seen; seen|=nw; fr|=nw; } return seen==S; }
int main(int argc,char**argv){
  char line[256]; long tot=0,kept=0; int mind=argc>1?atoi(argv[1]):3; int slack=argc>2?atoi(argv[2]):0; int keepbip=argc>3?atoi(argv[3]):0;
  while(fgets(line,sizeof line,stdin)){
    n=line[0]-63; int i,j,bit=0; const char*p=line+1; memset(adj,0,sizeof adj);
    for(j=1;j<n;j++) for(i=0;i<j;i++){ int c=p[bit/6]-63; if((c>>(5-bit%6))&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++; }
    tot++;
    int dmin=99,dmax=0; for(i=0;i<n;i++){int d=__builtin_popcount(adj[i]); if(d<dmin)dmin=d; if(d>dmax)dmax=d;}
    if(dmin<mind || dmax>dmin+1+slack) continue;
    int bip=1;
    { int col[32]; for(i=0;i<n;i++) col[i]=-1; int st[32],sp=0; col[0]=0; st[sp++]=0; while(sp&&bip){int v=st[--sp]; unsigned a=adj[v]; while(a){int w=__builtin_ctz(a); a&=a-1; if(col[w]<0){col[w]=1-col[v]; st[sp++]=w;} else if(col[w]==col[v]) bip=0;}} }
    if(bip && !keepbip) continue;
    unsigned full=(1u<<n)-1,S; int tree=0,alpha=0; int ok=1; int lim=dmin+2+slack;
    for(S=1;S<=full&&ok;S++){ int sz=__builtin_popcount(S); if(sz<=tree && sz<=alpha) continue;
      int e=0; unsigned T=S; while(T){int v=__builtin_ctz(T); T&=T-1; e+=__builtin_popcount(adj[v]&S);} e/=2;
      if(e==0){ if(sz>alpha) alpha=sz; }
      if(e==sz-1 && sz>tree && conn(S)){ tree=sz; if(tree>lim) ok=0; } }
    if(!ok) continue;
    int kap=dmin; for(S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz>=kap||sz>=n-1) continue; if(!conn(full&~S)) kap=sz; }
    // diameter
    int diam=0; for(i=0;i<n;i++){ unsigned seen=1u<<i, fr=seen; int d=0; while(seen!=full){ unsigned nw=0,f=fr; while(f){int v=__builtin_ctz(f); f&=f-1; nw|=adj[v];} nw&=~seen; if(!nw){d=99;break;} seen|=nw; fr=nw; d++; } if(d>diam) diam=d; }
    // nbhd property: every maximal independent set is contained in a neighbourhood
    int nb=1; for(S=1;S<=full&&nb;S++){ int ind=1; unsigned T=S, cn=full; while(T){int v=__builtin_ctz(T); T&=T-1; if(adj[v]&S){ind=0;break;} cn&=adj[v];} if(ind && !cn) nb=0; }
    kept++; line[strcspn(line,"\n")]=0;
    printf("n=%d d=%d D=%d kappa=%d alpha=%d tree=%d diam=%d bip=%d nbhd=%d %s\n",n,dmin,dmax,kap,alpha,tree,diam,bip,nb,line);
  }
  fprintf(stderr,"graphs read %ld, kept %ld\n",tot,kept); return 0;
}
