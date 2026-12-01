#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static int depth(unsigned mask,int x){ unsigned seen=1u<<x, fr=seen; int d=0; while(1){ unsigned nx=0,f=fr; while(f){int v=__builtin_ctz(f); f&=f-1; nx|=adj[v]&mask;} nx&=~seen; if(!nx) return d; seen|=nx; fr=nx; d++; } }
static unsigned short d[1<<12];
static int hampath(void){ unsigned full=(1u<<n)-1; for(unsigned m=1;m<=full;m++){ if((m&(m-1))==0){ d[m]=m; continue;} unsigned short e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e;} return d[full]!=0; }
static unsigned char istree[1<<12];
int main(){ char line[256]; long cnt=0,cuts=0,fail[4]={0,0,0,0}; long wfail=0; int printed=0;
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  unsigned full=(1u<<n)-1; if(hampath()) continue; cnt++;
  int kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} istree[S]= (e==2*(c-1)) && conn(S); }
  for(unsigned S=1;S<=full;S++){ if(__builtin_popcount(S)!=kappa) continue; if(conn(full&~S)) continue; cuts++; int best[4]={0,0,0,0};
    unsigned U=full&~S; unsigned ss=S; while(ss){ int x=__builtin_ctz(ss); ss&=ss-1; for(unsigned sub=U;;sub=(sub-1)&U){ unsigned W=sub|(1u<<x); if(istree[W]){ int c=__builtin_popcount(W); int dp=depth(W,x); for(int D=1;D<=3;D++) if(dp<=D && c>best[D]) best[D]=c; } if(!sub) break; } }
    for(int D=1;D<=3;D++) if(best[D]<kappa+3) fail[D]++;
    if(best[2]<kappa+3 && printed<4){ printed++; line[strcspn(line,"\n")]=0; printf("DEPTH2FAIL %s n=%d kappa=%d S=%x best1=%d best2=%d best3=%d\n",line,n,kappa,S,best[1],best[2],best[3]); }
  }
 }
 fprintf(stderr,"n=%d nontraceable=%ld mincuts=%ld  fail depth<=1 (star): %ld   depth<=2: %ld   depth<=3: %ld\n",n,cnt,cuts,fail[1],fail[2],fail[3]); return 0; }
