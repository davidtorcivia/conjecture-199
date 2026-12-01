// tough.c [exactmax] < lines: toughness. For n <= exactmax (default 26): exact, by enumerating every vertex subset R = V-S and
// counting components of G[R] (tau = min |S|/c(G-S) over c>=2). For larger n: upper bounds only, from (a) S = V - I for a maximum
// independent set I, (b) randomised local search over S. Reported as fractions.
#include "tfn.h"
int main(int argc,char**argv){ int exactmax=argc>1?atoi(argv[1]):26;
  while(g_readline(stdin)){
    if(n<=exactmax){ long bs=1,bc=0; u64 full=(n==64)?~0ULL:((1ULL<<n)-1); u64 a64[64]; for(int i=0;i<n;i++) a64[i]=(u64)adj[i]; u64 bestR=0; bs=n; bc=1; // ratio bs/bc
      for(u64 R=1;R<full;R++){ int r=__builtin_popcountll(R); int s=n-r; if((long)s*bc>=bs*(long)r) continue; // c<=r, so s/c>=s/r; skip if cannot beat
        int c=0; u64 rem=R; while(rem){ u64 seen=rem&-rem, fr=seen; while(fr){ int v=__builtin_ctzll(fr); fr&=fr-1; u64 nw=a64[v]&rem&~seen; seen|=nw; fr|=nw; } rem&=~seen; c++; }
        if(c>=2 && (long)s*bc<bs*(long)c){ bs=s; bc=c; bestR=R; } }
      printf("%s n=%d toughness=%ld/%ld=%.4f (exact, all subsets)\n",g_label,n,bs,bc,(double)bs/bc); }
    else { int al=g_alpha(); M I=a_set; int c=g_ncomp(I); /* I independent: c=al */ int s=n-al; double best=(double)s/al; int bs=s,bc=al;
      // local search: start from S = V-I, flip vertices
      for(int rep=0;rep<200;rep++){ M S=ALL&~I; if(rep) for(int i=0;i<n/4;i++){ int v=rnd()%n; S^=B(v); }
        int cs=pc(S), cc=g_ncomp(ALL&~S); 
        for(int it=0;it<3000;it++){ int v=rnd()%n; M S2=S^B(v); int s2=pc(S2); if(s2==0||s2>=n-1) continue; int c2=g_ncomp(ALL&~S2); if(c2<2) continue;
          if(cc<2 || (long)s2*cc<=(long)cs*c2){ S=S2; cs=s2; cc=c2; if(cc>=2 && (double)cs/cc<best){ best=(double)cs/cc; bs=cs; bc=cc; } } } }
      printf("%s n=%d toughness<=%d/%d=%.4f (upper bound: local search; (n-alpha)/alpha=%d/%d=%.4f)\n",g_label,n,bs,bc,best,s,al,(double)s/al); }
    fflush(stdout); }
  return 0; }
