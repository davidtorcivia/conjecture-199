// walk.c steps seed outfile [dumpevery] < one seed graph (TFN, verified here with a full search)
// Random walk on TFN graphs by 2-switches ab,cd -> ac,bd. A proposal is accepted iff the result is triangle-free, connected,
// non-bipartite, has kappa' == kappa (max-flow) and no induced tree on kappa+3 vertices. Since the current graph has no such
// tree, any such tree in the new graph contains a changed pair, hence contains a or d: searching roots a, then d (a excluded)
// is exhaustive. Every accepted graph is tested for a Hamilton cycle (heuristic, verified cycle). Graphs for which no cycle is
// found are written to outfile with label NOHC_*; every `dumpevery`-th accepted graph is written too (for independent rechecks).
#include "tfn.h"
#include <time.h>
int main(int argc,char**argv){ long steps=atol(argv[1]); rs^=(u64)atol(argv[2])*0x9E3779B97F4A7C15ULL; rnd(); rnd(); FILE*out=fopen(argv[3],"a"); int dump=argc>4?atoi(argv[4]):50;
  if(!g_readline(stdin)) return 1; char lab[256]; strcpy(lab,g_label);
  int K=g_kappa(); if(g_hastree(K+3,0,(long)4e18)!=0||!g_trifree()||g_bip()){ fprintf(stderr,"seed is not TFN\n"); return 1; }
  int ea[MAXN*MAXN/2],eb[MAXN*MAXN/2],m; long acc=0,prop=0,nohc=0; int cy[MAXN]; time_t t0=time(0); int amin=999,amax=0;
  for(long s=0;s<steps;s++){
    m=0; for(int i=0;i<n;i++){ M a=adj[i]; while(a){int j=lo(a); a&=a-1; ea[m]=i; eb[m]=j; m++;} } // ordered edges
    int e1=rnd()%m,e2=rnd()%m; int a=ea[e1],b=eb[e1],c=ea[e2],d=eb[e2];
    if(a==c||a==d||b==c||b==d) continue; if((adj[a]>>c)&1) continue; if((adj[b]>>d)&1) continue;
    M sa=adj[a],sb=adj[b],sc=adj[c],sd=adj[d];
    adj[a]&=~B(b); adj[b]&=~B(a); adj[c]&=~B(d); adj[d]&=~B(c);
    int ok=!((adj[a]&adj[c])||(adj[b]&adj[d]));
    if(ok){ g_add(a,c); g_add(b,d); prop++;
      ok=g_conn_mask(ALL)&&!g_bip();
      if(ok){ t_target=K+3; t_nodes=0; t_limit=(long)4e18; ok=(t_rec(B(a),adj[a],0,0,1)==0)&&(t_rec(B(d),adj[d],0,B(a),1)==0); }
      if(ok) ok=(g_kappa()==K);
    }
    if(!ok){ adj[a]=sa; adj[b]=sb; adj[c]=sc; adj[d]=sd; adj[c]&=~B(a); adj[d]&=~B(b); /* restore exactly */ adj[a]=sa; adj[b]=sb; adj[c]=sc; adj[d]=sd; continue; }
    acc++;
    int hc=g_hamcycle(cy,300,300000); if(hc&&!g_checkcycle(cy)){ fprintf(stderr,"BAD CYCLE\n"); return 2; }
    char L[300];
    if(!hc){ nohc++; sprintf(L,"NOHC_%s_s%s_%ld",lab,argv[2],acc); g_writeline(out,L); fflush(out); fprintf(stderr,"!!! no Hamilton cycle found by heuristic at accepted step %ld\n",acc); }
    else if(acc%dump==0){ sprintf(L,"W_%s_s%s_%ld",lab,argv[2],acc); g_writeline(out,L); fflush(out); }
    if(acc%200==0){ int al=g_alpha(); if(al<amin)amin=al; if(al>amax)amax=al; fprintf(stderr,"accepted %ld / proposed %ld / steps %ld, alpha now %d (range %d..%d), noHC %ld, %lds\n",acc,prop,s,al,amin,amax,nohc,(long)(time(0)-t0)); fflush(stderr); }
  }
  // final full recheck of the last graph (guards against any error in the incremental argument)
  int full=(g_hastree(K+3,0,(long)4e18)==0)&&g_kappa_allpairs()==K&&g_trifree();
  fprintf(stderr,"FINAL %s seed %s: accepted %ld, proposed(triangle-free) %ld, steps %ld, no-Hamilton-cycle-found %ld, last graph full recheck member=%d, %lds\n",lab,argv[2],acc,prop,steps,nohc,full,(long)(time(0)-t0));
  return 0; }
