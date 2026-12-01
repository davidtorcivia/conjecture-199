#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static unsigned short d[1<<13];
static int hampath(void){ unsigned full=(1u<<n)-1; for(unsigned m=1;m<=full;m++){ if((m&(m-1))==0){ d[m]=m; continue;} unsigned short e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e;} return d[full]!=0; }
int main(){ char line[256]; long hist[16][16]; memset(hist,0,sizeof hist); long shapes[16][16][16]; memset(shapes,0,sizeof shapes); int printed=0;
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  unsigned full=(1u<<n)-1; if(hampath()) continue;
  int kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  if(kappa<2) continue;
  int tree=0; for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); if(c<=tree) continue; int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} if(e!=2*(c-1)) continue; if(conn(S)) tree=c; }
  hist[kappa][tree-kappa]++;
  if(tree==kappa+3){ /* shapes of max trees: max degree and #leaves; record whether a star exists, and min maxdeg */
    int minmaxdeg=99, hasstar=0; for(unsigned S=1;S<=full;S++){ if(__builtin_popcount(S)!=tree) continue; int e=0,md=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; int dg=__builtin_popcount(adj[v]&S); e+=dg; if(dg>md) md=dg;} if(e!=2*(tree-1)||!conn(S)) continue; if(md<minmaxdeg) minmaxdeg=md; if(md==tree-1) hasstar=1; }
    shapes[kappa][hasstar][minmaxdeg]++;
    if(!hasstar && printed<12){ printed++; line[strcspn(line,"\n")]=0; printf("NOSTAR %s n=%d kappa=%d tree=%d minmaxdeg=%d\n",line,n,kappa,tree,minmaxdeg);} }
 }
 for(int k=2;k<8;k++){ for(int e=0;e<10;e++) if(hist[k][e]) fprintf(stderr,"n=%d kappa=%d tree-kappa=%d : %ld\n",n,k,e,hist[k][e]); for(int s=0;s<2;s++) for(int m=0;m<16;m++) if(shapes[k][s][m]) fprintf(stderr,"   tight kappa=%d hasstar=%d minmaxdeg=%d : %ld\n",k,s,m,shapes[k][s][m]); }
 return 0; }
