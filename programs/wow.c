#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int n; static unsigned adj[16];
static int connected_mask(unsigned mask){ if(!mask) return 1; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static int hampath(void){ static unsigned char dp[1<<12]; /* dp[mask] = bitset of end vertices: need up to 12 bits -> use unsigned short */ static unsigned short d[1<<12]; unsigned full=(1u<<n)-1; for(unsigned m=1;m<=full;m++){ unsigned short e=0; if((m&(m-1))==0){ d[m]=m; continue;} for(int v=0;v<n;v++) if(m>>v&1){ if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e;} (void)dp; return d[full]!=0; }
int main(int argc,char**argv){ char line[256]; long cnt=0,c189=0,c199=0; 
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  cnt++; if(hampath()) continue;
  unsigned full=(1u<<n)-1;
  /* 189 */
  int deg[16]; for(int v=0;v<n;v++) deg[v]=__builtin_popcount(adj[v]); int s[16]; memcpy(s,deg,sizeof s); for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(s[b]<s[a]){int t=s[a];s[a]=s[b];s[b]=t;}
  int maxde=0; for(int v=0;v<n;v++){ unsigned seen=1u<<v, fr=seen, even=seen; int dist=0; while(fr){ unsigned nx=0; unsigned f=fr; while(f){int u=__builtin_ctz(f); f&=f-1; nx|=adj[u];} nx&=~seen; seen|=nx; dist++; if(dist%2==0) even|=nx; fr=nx;} int c=__builtin_popcount(even); if(c>maxde) maxde=c; }
  if(maxde<=1+s[1]){ c189++; line[strcspn(line,"\n")]=0; printf("C189 %s n=%d maxde=%d sigma=%d\n",line,n,maxde,s[1]); }
  /* 199: kappa */
  int kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!connected_mask(full&~S)) kappa=c; }
  int tree=0; for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); if(c<=tree) continue; int e=0; for(int v=0;v<n;v++) if(S>>v&1) e+=__builtin_popcount(adj[v]&S); if(e/2!=c-1) continue; if(connected_mask(S)) tree=c; }
  int lhs=tree-2; if(lhs<0) lhs=0; if(lhs<=kappa){ c199++; line[strcspn(line,"\n")]=0; printf("C199 %s n=%d tree=%d kappa=%d\n",line,n,tree,kappa); }
 }
 fprintf(stderr,"graphs=%ld c189=%ld c199=%ld\n",cnt,c189,c199); return 0; }
