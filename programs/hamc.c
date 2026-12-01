/* reads n and n adjacency masks (decimal); prints up to K Hamiltonian cycles through vertex 0 (one per line) or NONE */
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){ int n; if(scanf("%d",&n)!=1) return 1; unsigned adj[32]; for(int i=0;i<n;i++) scanf("%u",&adj[i]);
 int K=argc>1?atoi(argv[1]):6; unsigned full=(1u<<n)-1; unsigned *dp=calloc((size_t)1<<n,sizeof(unsigned)); dp[1]=1;
 for(unsigned m=3;m<=full;m+=2){ unsigned e=0, mm=m&~1u; while(mm){ unsigned vb=mm&-mm; mm^=vb; int v=__builtin_ctz(vb); if(dp[m^vb]&adj[v]) e|=vb; } dp[m]=e; }
 unsigned ends=dp[full]&adj[0]; if(!ends){ printf("NONE\n"); return 0; }
 int c=0; while(ends && c<K){ unsigned vb=ends&-ends; ends^=vb; int v=__builtin_ctz(vb); unsigned m=full; printf("%d",v); while(m!=1){ m^=1u<<v; unsigned cc=dp[m]&adj[v]; v=__builtin_ctz(cc); printf(" %d",v);} printf("\n"); c++; }
 return 0; }
