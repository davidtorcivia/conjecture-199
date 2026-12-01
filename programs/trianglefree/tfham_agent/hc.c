// hc.c < lines: Hamilton cycle by rotation-extension heuristic (verified), degrees, alpha. No membership test.
#include "tfn.h"
int main(void){ long tot=0,ok=0; while(g_readline(stdin)){ tot++; int dmin,dmax; g_degs(&dmin,&dmax); int cy[MAXN]; int hc=g_hamcycle(cy,500,400000); if(hc&&!g_checkcycle(cy)) return 2; if(hc) ok++; int al=g_alpha();
    printf("%s n=%d dmin=%d dmax=%d alpha=%d hamcycle=%s\n",g_label,n,dmin,dmax,al,hc?"yes(verified)":"NOTFOUND"); fflush(stdout); }
  fprintf(stderr,"%ld graphs, Hamilton cycle found in %ld\n",tot,ok); return 0; }
