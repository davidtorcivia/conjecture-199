#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static unsigned compof(unsigned mask,int v){ unsigned seen=1u<<v, fr=seen; while(fr){ int u=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[u]&mask&~seen; seen|=nb; fr|=nb;} return seen; }
static unsigned short d[1<<12];
static int hampath(void){ unsigned full=(1u<<n)-1; for(unsigned m=1;m<=full;m++){ if((m&(m-1))==0){ d[m]=m; continue;} unsigned short e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e;} return d[full]!=0; }
static unsigned char istree[1<<12];
int main(){ char line[256]; long tight=0, hasfull=0, nofull=0; long chist[16]; memset(chist,0,sizeof chist); int printed=0;
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  unsigned full=(1u<<n)-1; if(hampath()) continue;
  int kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  if(kappa<2) continue;
  int tree=0; for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} istree[S]=(e==2*(c-1))&&conn(S); if(istree[S]&&c>tree) tree=c; }
  if(tree!=kappa+3) continue; tight++;
  /* does some min cut leave kappa+2 components? record max #components over min cuts */
  int maxc=0; for(unsigned S=1;S<=full;S++){ if(__builtin_popcount(S)!=kappa) continue; unsigned U=full&~S; if(conn(U)) continue; int c=0; unsigned rem=U; while(rem){ unsigned comp=compof(U,__builtin_ctz(rem)); rem&=~comp; c++; } if(c>maxc) maxc=c; }
  chist[maxc]++; if(maxc==kappa+2) hasfull++; else { nofull++; if(printed<8){ printed++; line[strcspn(line,"\n")]=0; printf("NOFULL %s n=%d kappa=%d maxcomponents=%d\n",line,n,kappa,maxc);} }
 }
 fprintf(stderr,"n=%d tight(kappa>=2)=%ld  with a min cut leaving kappa+2 comps=%ld  without=%ld\n",n,tight,hasfull,nofull); return 0; }
