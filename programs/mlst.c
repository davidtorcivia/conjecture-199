#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static int eu[64],ev[64],ne; static unsigned tadj[16]; static int par[16];
static int find(int x){ while(par[x]!=x) x=par[x]; return x; }
static unsigned wl[4096]; static int nw; static int kappa;
static int minleaves; static long cntmin, cntgood;
static void leafcount_and_check(void){ int leaves=0; for(int v=0;v<n;v++) if(__builtin_popcount(tadj[v])==1) leaves++;
  if(leaves>minleaves) return; if(leaves<minleaves){ minleaves=leaves; cntmin=0; cntgood=0; }
  cntmin++; int good=0; for(int i=0;i<nw&&!good;i++){ unsigned W=wl[i]; int e=0; unsigned ww=W; while(ww){int v=__builtin_ctz(ww); ww&=ww-1; e+=__builtin_popcount(tadj[v]&W);} if(e==2*(__builtin_popcount(W)-1)) good=1; } if(good) cntgood++; }
static void rec(int idx,int used){ if(used==n-1){ leafcount_and_check(); return; } if(ne-idx<n-1-used) return;
  int a=eu[idx],b=ev[idx]; int ra=find(a),rb=find(b);
  if(ra!=rb){ par[ra]=rb; tadj[a]|=1u<<b; tadj[b]|=1u<<a; rec(idx+1,used+1); tadj[a]&=~(1u<<b); tadj[b]&=~(1u<<a); par[ra]=ra; }
  rec(idx+1,used); }
int main(){ char line[256]; long graphs=0,all=0,some=0,none=0; int printed=0;
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  line[strcspn(line,"\n")]=0; unsigned full=(1u<<n)-1;
  static unsigned short d[1<<12]; int tr=0; for(unsigned m=1;m<=full;m++){ if((m&(m-1))==0){ d[m]=m; continue;} unsigned short e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e; } if(d[full]) continue;
  kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  if(kappa<2) continue; graphs++;
  nw=0; for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); if(c<kappa+3) continue; int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} if(e==2*(c-1)&&conn(S)) wl[nw++]=S; }
  ne=0; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(adj[a]>>b&1){ eu[ne]=a; ev[ne]=b; ne++; }
  for(int v=0;v<n;v++){ par[v]=v; tadj[v]=0; } minleaves=99; cntmin=cntgood=0; rec(0,0);
  if(cntgood==cntmin) all++; else if(cntgood>0) some++; else { none++; if(printed<6){printed++; printf("NONE %s kappa=%d minleaves=%d trees=%ld\n",line,kappa,minleaves,cntmin);} }
 }
 fprintf(stderr,"n=%d nontraceable(kappa>=2)=%ld | EVERY min-leaf spanning tree contains an induced (kappa+3)-subtree: %ld | SOME do: %ld | NONE: %ld\n",n,graphs,all,some,none); return 0; }
