// fracchk.c [-vt] [Tmax] < lines: for each triangle-free base graph B report
//   maxleaf-test at t=1000 (fractional membership: B[t] in class for all large t), and the least t<=Tmax with B[t] in the class,
//   where kappa(B[t]) = t*kappa(B) (valid for twin-free... here: min over vertex cuts of B and neighbourhoods; we use t*kappa(B),
//   which is exact when B is not complete: every minimal cut of B[t] is a union of whole twin classes).
#include "wtree.h"
int main(int argc,char**argv){ int vt=0,T=12; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-vt")) vt=1; else T=atoi(argv[i]); }
  while(g_readline(stdin)){ int dmin,dmax; g_degs(&dmin,&dmax); int tf=g_trifree(),bip=g_bip(); int kap=g_kappa(); int al=g_alpha();
    for(int v=0;v<n;v++) wv[v]=1000; int r=g_wtree(1000*kap+3,vt,(long)2e10);
    printf("%s n=%d dmin=%d dmax=%d trifree=%d bip=%d kappaB=%d alphaB=%d n/k=%.3f fractional_member=%s",g_label,n,dmin,dmax,tf,bip,kap,al,(double)n/kap,r==0?"YES":(r==1?"no":"UNDECIDED"));
    if(r==0){ int t0=-1; for(int t=1;t<=T;t++){ for(int v=0;v<n;v++) wv[v]=t; if(g_wtree(t*kap+3,vt,(long)4e18)==0){ t0=t; break; } }
      if(t0>0){ for(int v=0;v<n;v++) wv[v]=t0; int tr=t0*kap+2; while(tr>1&&g_wtree(tr,vt,(long)4e18)!=1) tr--; printf(" min_t=%d: n=%d kappa=%d tree=%d alpha=%d",t0,n*t0,kap*t0,tr,al*t0); } else printf(" min_t>%d",T); }
    else if(r==1){ printf(" witness_tree_val=%d size=%d",w_best,pc(w_found)); }
    printf("\n"); fflush(stdout); }
  return 0; }
