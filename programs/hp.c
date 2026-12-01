// oracle: read n and n adjacency masks; print a Hamiltonian path (vertex list) or "NONE"
#include <stdio.h>
#include <stdlib.h>
int main(){ int n; if(scanf("%d",&n)!=1) return 1; unsigned adj[24]; for(int i=0;i<n;i++) scanf("%u",&adj[i]);
  unsigned full=(1u<<n)-1; unsigned *pe=calloc((size_t)1<<n,sizeof(unsigned));
  for(unsigned Q=1;Q<=full;Q++){ if(!(Q&(Q-1))){ pe[Q]=Q; continue; } unsigned r=0,t=Q; while(t){ int v=__builtin_ctz(t); t&=t-1; if(pe[Q&~(1u<<v)]&adj[v]) r|=1u<<v; } pe[Q]=r; }
  if(!pe[full]){ printf("NONE\n"); return 0; }
  unsigned Q=full; int v=__builtin_ctz(pe[full]); while(1){ printf("%d ",v); Q&=~(1u<<v); if(!Q) break; unsigned c=pe[Q]&adj[v]; v=__builtin_ctz(c); } printf("\n"); return 0; }
