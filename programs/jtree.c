#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static unsigned compof(unsigned mask,int v){ unsigned seen=1u<<v, fr=seen; while(fr){ int u=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[u]&mask&~seen; seen|=nb; fr|=nb;} return seen; }
static unsigned char istree[1<<12]; static int kappa,maxlen; static int path[16];
static long cases,failAll,failK2,failSub; static int printed; static char line[256];
/* for independent set J (bitmask): best tree containing all of J; best |T∩J| among trees of size>=kappa+3 */
static void checkJ(unsigned J){ unsigned full=(1u<<n)-1; int allJ=0, bestcap=0, sub=0; int jn=__builtin_popcount(J);
  for(unsigned W=1;W<=full;W++){ if(!istree[W]) continue; int c=__builtin_popcount(W); if(c<kappa+3) continue; int cap=__builtin_popcount(W&J); if(cap>bestcap) bestcap=cap; if((W&J)==J) allJ=1; if(cap>=kappa+2 && c==cap+1) sub=1; }
  cases++; if(!allJ) failAll++; if(bestcap<kappa+2) failK2++; if(!sub) failSub++;
  if(bestcap<kappa+2 && printed<5){ printed++; printf("FAILK2 %s kappa=%d |J|=%d bestcap=%d\n",line,kappa,jn,bestcap); } }
static void dfs(int len,unsigned used){ int last=path[len-1]; unsigned nb=adj[last]&~used; int ext=0;
  while(nb){ int v=__builtin_ctz(nb); nb&=nb-1; ext=1; path[len]=v; dfs(len+1,used|(1u<<v)); }
  if(!ext && len==maxlen && path[0]<path[len-1]){ unsigned full=(1u<<n)-1; unsigned rest=full&~used; unsigned rem=rest;
    while(rem){ unsigned H=compof(rest,__builtin_ctz(rem)); rem&=~H; unsigned NH=0; unsigned hh=H; while(hh){int v=__builtin_ctz(hh); hh&=hh-1; NH|=adj[v];} NH&=used;
      unsigned J=1u<<path[0]; for(int i=0;i+1<len;i++) if(NH>>path[i]&1) J|=1u<<path[i+1];
      unsigned hs=H; while(hs){ int h=__builtin_ctz(hs); hs&=hs-1; checkJ(J|(1u<<h)); } } } }
static int lp[1<<12][12];
int main(){ long graphs=0;
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  line[strcspn(line,"\n")]=0; unsigned full=(1u<<n)-1;
  /* longest path length via DP over (mask,end) */
  maxlen=1; static unsigned short d[1<<12]; for(unsigned m=1;m<=full;m++){ if((m&(m-1))==0){ d[m]=m; continue;} unsigned short e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e; if(e){int c=__builtin_popcount(m); if(c>maxlen) maxlen=c;} }
  if(maxlen==n) continue; graphs++;
  kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  if(kappa<2) continue;
  for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} istree[S]=(e==2*(c-1))&&conn(S); }
  for(int s=0;s<n;s++){ path[0]=s; dfs(1,1u<<s); }
 }
 fprintf(stderr,"n=%d nontraceable=%ld  (kappa>=2) cases(P,H,h)=%ld  no tree containing ALL of J: %ld   no tree(>=k+3) capturing k+2 of J: %ld   no tree = (k+2 of J)+1 connector: %ld\n",n,graphs,cases,failAll,failK2,failSub); return 0; }
