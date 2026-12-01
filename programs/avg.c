#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static unsigned short d[1<<12];
static int hampath(void){ unsigned full=(1u<<n)-1; for(unsigned m=1;m<=full;m++){ if((m&(m-1))==0){ d[m]=m; continue;} unsigned short e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e;} return d[full]!=0; }
static unsigned char istree[1<<12];
int main(){ char line[256]; long cnt=0,cuts=0,badavg=0,badmax=0; long hist[40]; memset(hist,0,sizeof hist); int printed=0;
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  unsigned full=(1u<<n)-1; if(hampath()) continue; cnt++;
  int kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} istree[S]= (e==2*(c-1)) && conn(S); }
  for(unsigned S=1;S<=full;S++){ if(__builtin_popcount(S)!=kappa) continue; if(conn(full&~S)) continue; cuts++; int sum=0,mx=0;
    unsigned ss=S; while(ss){ int x=__builtin_ctz(ss); ss&=ss-1; int bx=0; unsigned allowed=(full&~S); for(unsigned sub=allowed;;sub=(sub-1)&allowed){ unsigned W=sub|(1u<<x); if(istree[W]){ int c=__builtin_popcount(W); if(c>bx) bx=c; } if(!sub) break; } sum+=bx-1; if(bx-1>mx) mx=bx-1; }
    int sl=sum-kappa*(kappa+2); if(sl<0){ badavg++; if(printed<5){printed++; line[strcspn(line,"\n")]=0; printf("BADAVG %s n=%d kappa=%d S=%x sum=%d\n",line,n,kappa,S,sum);} } if(mx<kappa+2) badmax++; if(sl>=0&&sl<40) hist[sl]++; }
 }
 fprintf(stderr,"n=%d nontraceable=%ld mincuts=%ld badavg=%ld badmax=%ld  slack hist:",n,cnt,cuts,badavg,badmax); for(int s=0;s<8;s++) fprintf(stderr," %ld",hist[s]); fprintf(stderr,"\n"); return 0; }
