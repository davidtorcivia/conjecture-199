#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static int isclique(unsigned m){ unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(((adj[v]|(1u<<v))&m)!=m) return 0;} return 1; }
static int isindep(unsigned m){ unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(adj[v]&m) return 0;} return 1; }
int main(){ char line[256]; long hyp[8]={0}, big[8]={0}, incomplete[8]={0}, incSplit[8]={0}; int printed=0;
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  unsigned full=(1u<<n)-1; int delta=n; for(int v=0;v<n;v++){int c=__builtin_popcount(adj[v]); if(c<delta) delta=c;}
  /* quick reject: greedy induced tree >= delta+3 */
  int best=0; for(int s=0;s<n && best<delta+3;s++){ unsigned T=1u<<s; int g=1; while(g){ g=0; for(int v=0;v<n;v++) if(!(T>>v&1) && __builtin_popcount(adj[v]&T)==1){ T|=1u<<v; g=1; } } int c=__builtin_popcount(T); if(c>best) best=c; }
  if(best>=delta+3) continue;
  int kappa=delta<n-1?delta:n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  if(best>=kappa+3) continue;
  int tree=best; for(unsigned S=1;S<=full && tree<kappa+3;S++){ int c=__builtin_popcount(S); if(c<=tree) continue; int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} if(e==2*(c-1)&&conn(S)) tree=c; }
  if(tree>=kappa+3) continue;
  int kk=kappa<7?kappa:7; hyp[kk]++;
  int alpha=0; for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); if(c<=alpha) continue; if(isindep(S)) alpha=c; }
  if(alpha<kappa+2) continue; big[kk]++;
  unsigned a2[16]; memcpy(a2,adj,sizeof a2); int ch=1; while(ch){ ch=0; for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if(!(a2[u]>>v&1) && __builtin_popcount(a2[u])+__builtin_popcount(a2[v])>=n-1){ a2[u]|=1u<<v; a2[v]|=1u<<u; ch=1; } }
  int complete=1; for(int u=0;u<n;u++) if(__builtin_popcount(a2[u])!=n-1) complete=0;
  if(!complete){ incomplete[kk]++; int split=0; for(unsigned Q=0;Q<=full && !split;Q++){ if(isclique(Q)&&isindep(full&~Q)) split=1; } if(split) incSplit[kk]++; if(printed<25){ printed++; line[strcspn(line,"\n")]=0; printf("CLOSURE-INCOMPLETE %s n=%d kappa=%d alpha=%d tree=%d %s\n",line,n,kappa,alpha,tree,split?"split":"non-split"); } }
 }
 fprintf(stderr,"n=%d",n); for(int k=1;k<7;k++) if(hyp[k]) fprintf(stderr," | kappa=%d: tree<=k+2: %ld, alpha>=k+2: %ld, closure incomplete: %ld (split %ld)",k,hyp[k],big[k],incomplete[k],incSplit[k]); fprintf(stderr,"\n"); return 0; }
