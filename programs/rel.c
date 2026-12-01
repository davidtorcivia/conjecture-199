#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
int main(){ char line[256]; long cnt=0,bad=0; static long hist[16][16][16]; 
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  cnt++; unsigned full=(1u<<n)-1;
  int kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  int tree=0, alpha=0; for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); int e=0; for(int v=0;v<n;v++) if(S>>v&1) e+=__builtin_popcount(adj[v]&S); e/=2; if(e==0 && c>alpha) alpha=c; if(c>tree && e==c-1 && conn(S)) tree=c; }
  int m = alpha < kappa+2 ? alpha : kappa+2;
  if(tree < m+1){ bad++; if(bad<=10){ line[strcspn(line,"\n")]=0; printf("BAD %s n=%d alpha=%d kappa=%d tree=%d\n",line,n,alpha,kappa,tree);} }
 }
 fprintf(stderr,"n=%d graphs=%ld bad=%ld\n",n,cnt,bad); return 0; }
