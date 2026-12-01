// wgro.c s < Grotzsch base line: weighted test for the degree-equalised Grotzsch blow-up with weights 3s (outer 5-cycle), 2s (inner), 4s (apex)
#include "wtree.h"
int main(int argc,char**argv){ int s=atoi(argv[1]); g_readline(stdin); for(int v=0;v<5;v++) wv[v]=3*s; for(int v=5;v<10;v++) wv[v]=2*s; wv[10]=4*s;
  int dmin=1<<30; for(int v=0;v<n;v++){ int d=wsum(adj[v]); if(d<dmin) dmin=d; }
  int r=g_wtree(dmin+3,0,(long)4e18); printf("s=%d weighted degree=%d: induced tree of value >= degree+3 %s (best value seen %d, tree vertices of base: ",s,dmin,r==1?"EXISTS":"does not exist",w_best); for(int v=0;v<n;v++) if((w_found>>v)&1) printf("%d ",v); printf(")\n"); return 0; }
