// wcount.c t < base line: number of search nodes for the weighted test at multiplicity t (root 0), with and without the bound
#include "wtree.h"
int main(int argc,char**argv){ int t=atoi(argv[1]); g_readline(stdin); int kap=g_kappa(); for(int v=0;v<n;v++) wv[v]=t; int r=g_wtree(t*kap+3,1,(long)4e18); printf("t=%d target=%d result=%d nodes=%ld best=%d\n",t,t*kap+3,r,w_nodes,w_best); return 0; }
