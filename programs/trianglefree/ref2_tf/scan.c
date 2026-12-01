// Read graph6 from stdin (geng -t -c output). Report triangle-free non-bipartite graphs
// with kappa>=KMIN (argv[1]) and tree<=kappa+2, with n,kappa,alpha,tree,degree range.
#include "tf.h"
int main(int argc, char **argv) {
    int kmin = argc>1 ? atoi(argv[1]) : 3;
    char line[256]; long long cnt=0, pass1=0, pass2=0, bip=0, found=0;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!read_g6(line)) continue;
        cnt++;
        int dmin=99, dmax=0;
        for (int i=0;i<N;i++){int d=POP(ADJ[i]); if(d<dmin)dmin=d; if(d>dmax)dmax=d;}
        if (dmax > dmin+1) continue;          // Lemma (i): degrees in {kappa,kappa+1}
        if (dmin < kmin) continue;            // kappa<=dmin, need kappa>=kmin... (kappa<=dmin)
        if (tree_search(dmin+3, ALL)) continue; // tree>=dmin+3>=kappa+3
        pass1++;
        int k = kappa();
        if (k < kmin) continue;
        if (k < dmin && tree_search(k+3, ALL)) continue;
        pass2++;
        if (bipartite()) { bip++; continue; }
        if (!trianglefree()) { fprintf(stderr,"not tf?\n"); continue; }
        int a = alpha(); int t = tree_search(0, ALL);
        found++;
        printf("%s n=%d kappa=%d alpha=%d tree=%d deg=%d..%d\n", line, N, k, a, t, dmin, dmax);
        fflush(stdout);
    }
    fprintf(stderr, "read=%lld pass_tree_delta=%lld pass_kappa=%lld bipartite=%lld found=%lld\n", cnt, pass1, pass2, bip, found);
    return 0;
}
