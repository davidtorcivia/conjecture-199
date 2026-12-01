// For connected non-complete G with m0 = ceil((tree-2)/kappa): record  max_S ( c(G-S) - (m0-1)|S| )  by (kappa, m0),
// and whether Win's condition for a spanning (m0+1)-tree, c(G-S) <= (m0-1)|S| + 2, holds.
#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int comps(unsigned mask){ int c=0; while(mask){ unsigned seen=mask&-mask, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb; } mask&=~seen; c++; } return c; }
int main(){ char line[64]; static long cnt[8][8], viol[8][8]; static int mx[8][8]; static char ex[8][8][32]; memset(mx,-99,sizeof mx);
  while(fgets(line,64,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=(line[1+k/6]-63)>>(5-k%6)&1; k++; if(b){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; int e2=0; for(int i=0;i<n;i++) e2+=__builtin_popcount(adj[i]); if(e2==n*(n-1)) continue;
    int kap=n; static int cc[1<<11];
    for(unsigned S=0;S<full;S++){ cc[S]=comps(full&~S); int sz=__builtin_popcount(S); if(cc[S]>1&&sz<kap) kap=sz; }
    int tr=1; for(unsigned S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz<=tr) continue; int ee=0; unsigned t=S; while(t){int v=__builtin_ctz(t); t&=t-1; ee+=__builtin_popcount(adj[v]&S);} if(ee==2*(sz-1)&&comps(S)==1) tr=sz; }
    int m0=(tr-2+kap-1)/kap; if(m0<1) m0=1; if(m0>6||kap>7) continue;
    int best=-99; for(unsigned S=0;S<full;S++){ int v=cc[S]-(m0-1)*__builtin_popcount(S); if(v>best) best=v; }
    cnt[kap][m0]++; if(best>2){ viol[kap][m0]++; } if(best>mx[kap][m0]){ mx[kap][m0]=best; strncpy(ex[kap][m0],line,31); }
  }
  for(int kp=1;kp<8;kp++) for(int m=1;m<7;m++) if(cnt[kp][m]) printf("kappa=%d m=%d: graphs %ld, max over S of c(G-S)-(m-1)|S| = %d, graphs exceeding 2: %ld, example %s",kp,m,cnt[kp][m],mx[kp][m],viol[kp][m],ex[kp][m]);
  return 0; }
