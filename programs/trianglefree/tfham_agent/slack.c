// slack.c [-vt] < lines: for fractional-member bases B: does B[t] have tree = kappa+1 for large t (i.e. only stars are near-tight)?
// Tests t=50: slack=1 iff no induced tree T of B with #int + 50*#leaves >= 50*kappa(B)+2. Also the least t with tree(B[t]) <= kappa+1.
#include "wtree.h"
int main(int argc,char**argv){ int vt=argc>1&&!strcmp(argv[1],"-vt");
  while(g_readline(stdin)){ int kap=g_kappa(); int al=g_alpha(); for(int v=0;v<n;v++) wv[v]=50; int r=g_wtree(50*kap+2,vt,(long)2e10);
    printf("%s n=%d kappaB=%d alphaB=%d a-k=%d n/k=%.3f slack_at_large_t=%s",g_label,n,kap,al,al-kap,(double)n/kap,r==0?"YES":(r==1?"no":"UNDECIDED"));
    if(r==0){ int t1=-1; for(int t=1;t<=40;t++){ for(int v=0;v<n;v++) wv[v]=t; if(g_wtree(t*kap+2,vt,(long)4e18)==0){ t1=t; break; } } printf(" least_t_with_tree<=kappa+1: %d (n=%d kappa=%d alpha=%d)",t1,n*t1,kap*t1,al*t1); }
    printf("\n"); fflush(stdout); }
  return 0; }
