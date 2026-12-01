#include <stdio.h>
#include <string.h>
#ifndef MODE
#define MODE 0
#endif
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static unsigned short d[1<<12];
static int hampath(void){ unsigned full=(1u<<n)-1; for(unsigned m=1;m<=full;m++){ if((m&(m-1))==0){ d[m]=m; continue;} unsigned short e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e;} return d[full]!=0; }
static unsigned char istree[1<<12];
int main(){ char line[256]; long cnt=0,bad=0, hist[12]; memset(hist,0,sizeof hist); long kh[8][2]; memset(kh,0,sizeof kh);
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  unsigned full=(1u<<n)-1; if(hampath()) continue; cnt++;
  int kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} istree[S]= (e==2*(c-1)) && conn(S); }
  int best=0, minS=99, minall=99; unsigned badS=0; int badx=-1;
  for(unsigned S=1;S<=full;S++){ if(__builtin_popcount(S)!=kappa) continue; if(conn(full&~S)) continue; int bestS=0;
    unsigned ss=S; while(ss){ int x=__builtin_ctz(ss); ss&=ss-1; int bx=0; unsigned allowed=(full&~S); for(unsigned sub=allowed;;sub=(sub-1)&allowed){ unsigned W=sub|(1u<<x); if(istree[W]){ int c=__builtin_popcount(W); if(c>bx) bx=c; } if(!sub) break; } if(bx>bestS) bestS=bx; if(bx<minall){minall=bx; badS=S; badx=x;} }
    if(bestS>best) best=bestS; if(bestS<minS) minS=bestS; }
  if(MODE==1) best=minS; if(MODE==2) best=minall;
  if(best<kappa+3 && bad<6) printf("  cut S=%x x=%d\n",badS,badx);
  int slack=best-(kappa+3); if(slack<0){ bad++; if(bad<=8){ line[strcspn(line,"\n")]=0; printf("BAD %s n=%d kappa=%d cuttree=%d\n",line,n,kappa,best);} }
  if(kappa<8) kh[kappa][slack<0]++;
  if(slack+3>=0&&slack+3<12) hist[slack+3]++;
 }
 fprintf(stderr,"n=%d nontraceable=%ld bad=%ld  slack hist(-3..):",n,cnt,bad); for(int s=0;s<12;s++) fprintf(stderr," %ld",hist[s]); fprintf(stderr,"\n"); for(int k=1;k<6;k++) if(kh[k][0]+kh[k][1]) fprintf(stderr,"   kappa=%d ok=%ld bad=%ld\n",k,kh[k][0],kh[k][1]); return 0; }
