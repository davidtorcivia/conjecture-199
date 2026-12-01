#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static unsigned short d[1<<13];
static int hampath(void){ unsigned full=(1u<<n)-1; for(unsigned m=1;m<=full;m++){ if((m&(m-1))==0){ d[m]=m; continue;} unsigned short e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e;} return d[full]!=0; }
int main(){ char line[256]; long cnt=0,pass1=0,pass2=0,found=0;
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  cnt++; unsigned full=(1u<<n)-1; int delta=n; for(int v=0;v<n;v++){int c=__builtin_popcount(adj[v]); if(c<delta) delta=c;}
  /* greedy induced tree */
  int best=0; for(int s=0;s<n && best<delta+3;s++){ unsigned T=1u<<s; int grown=1; while(grown){ grown=0; for(int v=0;v<n;v++) if(!(T>>v&1) && __builtin_popcount(adj[v]&T)==1){ T|=1u<<v; grown=1; } } int c=__builtin_popcount(T); if(c>best) best=c; }
  if(best>=delta+3) continue; pass1++;
  int kappa=delta<n-1?delta:n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  if(best>=kappa+3) continue;
  int tree=best; for(unsigned S=1;S<=full && tree<kappa+3;S++){ int c=__builtin_popcount(S); if(c<=tree) continue; int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} if(e!=2*(c-1)) continue; if(conn(S)) tree=c; }
  if(tree>=kappa+3) continue; pass2++;
  if(!hampath()){ found++; line[strcspn(line,"\n")]=0; printf("COUNTEREXAMPLE %s n=%d tree=%d kappa=%d\n",line,n,tree,kappa); fflush(stdout);} }
 fprintf(stderr,"graphs=%ld pass1=%ld pass2=%ld found=%ld\n",cnt,pass1,pass2,found); return 0; }
