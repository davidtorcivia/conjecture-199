// chk.c: full invariant report for graphs given one per line ("label n m a b a b ...").
// usage: chk [-vt] [-all] [-cyc] [-q]   -vt: assume vertex-transitive in the tree search (root 0 only)
//   -all: report all graphs (default: only TFN class members: triangle-free, non-bipartite, connected, kappa>=3, no induced tree on kappa+3)
//   -cyc: print the Hamilton cycle found      -q: skip alpha / exact tree number / hamiltonicity for non-members
#include "tfn.h"
int main(int argc,char**argv){ int vt=0,all=0,cyc=0; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-vt")) vt=1; if(!strcmp(argv[i],"-all")) all=1; if(!strcmp(argv[i],"-cyc")) cyc=1; }
  long tot=0,kept=0;
  while(g_readline(stdin)){ tot++;
    int dmin,dmax; g_degs(&dmin,&dmax); int tf=g_trifree(); int conn=g_conn_mask(ALL); int bip=conn?g_bip():0;
    int kap=conn?g_kappa():0; int member=0; int r=-1;
    if(tf&&conn&&!bip&&kap>=3){ r=g_hastree(kap+3,vt,(long)4e18); member=(r==0); }
    if(!member&&!all) continue;
    kept++;
    printf("%s n=%d m=%d dmin=%d dmax=%d trifree=%d bip=%d kappa=%d member=%d",g_label,n,g_edges(),dmin,dmax,tf,bip,kap,member);
    if(member){ long tn=t_nodes; int tr=kap+2; while(tr>1 && g_hastree(tr,vt,(long)4e18)!=1) tr--; int al=g_alpha(); int diam=g_diam();
      int cy[MAXN]; int hc=g_hamcycle(cy,200,200000); if(hc&&!g_checkcycle(cy)){ fprintf(stderr,"BAD CYCLE\n"); return 2; }
      printf(" tree=%d alpha=%d a-k=%d diam=%d n/k=%.3f hamcycle=%s treenodes=%ld",tr,al,al-kap,diam,(double)n/kap,hc?"yes":"NOTFOUND",tn);
      if(hc&&cyc){ printf(" cycle:"); for(int i=0;i<n;i++) printf(" %d",cy[i]); }
    }
    printf("\n"); fflush(stdout);
  }
  fprintf(stderr,"read %ld graphs, reported %ld\n",tot,kept); return 0; }
