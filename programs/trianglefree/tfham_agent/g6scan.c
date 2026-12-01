// g6scan.c: stdin = graph6 lines (from geng -t -c -dD -D(D+1) n). Keeps non-bipartite graphs with no induced tree on delta+3
// vertices (necessary for class membership because kappa<=delta), then computes kappa and tests the exact condition.
// Prints every TFN class member (kappa>=3) with n, kappa, degrees, alpha, tree.
#include "tfn.h"
int main(void){ char line[512]; long tot=0,nonbip=0,pass=0,mem=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>') continue; int nn=line[0]-63; g_clear(nn); int bit=0; const char*p=line+1;
    for(int j=1;j<nn;j++) for(int i=0;i<j;i++){ int c=p[bit/6]-63; if((c>>(5-bit%6))&1) g_add(i,j); bit++; }
    tot++; if(!g_trifree()){ fprintf(stderr,"input has a triangle\n"); return 2; }
    if(g_bip()) continue; nonbip++; int dmin,dmax; g_degs(&dmin,&dmax);
    if(g_hastree(dmin+3,0,(long)4e18)==1) continue; pass++;
    int kap=g_kappa(); int member=(kap>=3)&&(kap==dmin||g_hastree(kap+3,0,(long)4e18)==0);
    line[strcspn(line,"\n")]=0;
    if(member){ mem++; int tr=kap+2; while(tr>1&&g_hastree(tr,0,(long)4e18)!=1) tr--; printf("MEMBER n=%d kappa=%d dmin=%d dmax=%d alpha=%d tree=%d %s\n",n,kap,dmin,dmax,g_alpha(),tr,line); }
    else printf("notree_on_delta+3_but_not_member n=%d kappa=%d dmin=%d dmax=%d %s\n",n,kap,dmin,dmax,line);
    fflush(stdout); }
  fprintf(stderr,"graphs read %ld, non-bipartite %ld, no induced tree on delta+3: %ld, class members %ld\n",tot,nonbip,pass,mem); return 0; }
