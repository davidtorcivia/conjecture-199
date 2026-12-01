// Referee toolkit: graphs on <= 64 vertices as uint64 adjacency masks.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define POP(x) __builtin_popcountll(x)
#define LOW(x) __builtin_ctzll(x)

static int N;
static u64 ADJ[64];
static u64 ALL;

static int read_g6(const char *s) {
    // returns 0 on failure
    int n;
    const unsigned char *p = (const unsigned char *)s;
    if (*p == '>') return 0;
    if (p[0] - 63 < 63) { n = p[0] - 63; p++; }
    else { n = ((p[1]-63)<<12)|((p[2]-63)<<6)|(p[3]-63); p += 4; }
    if (n > 64) return 0;
    N = n; for (int i=0;i<n;i++) ADJ[i]=0;
    ALL = (n==64)? ~0ULL : ((1ULL<<n)-1);
    int k = 0, bits = 0, cur = 0;
    for (int j=1;j<n;j++) for (int i=0;i<j;i++) {
        if (bits == 0) { cur = *p++ - 63; bits = 6; }
        bits--;
        if ((cur >> bits) & 1) { ADJ[i] |= 1ULL<<j; ADJ[j] |= 1ULL<<i; }
        k++;
    }
    return 1;
}

// ---------- induced trees ----------
static int TBEST, TTARGET; static long long TNODES;
static u64 TBESTSET;
// returns 1 if target reached (when TTARGET>0)
static int trec(u64 T, int t, u64 ones, u64 twos, u64 X) {
    TNODES++;
    if (t > TBEST) { TBEST = t; TBESTSET = T; if (TTARGET && t >= TTARGET) return 1; }
    u64 avail = ones & ~X & ~T;
    if (!avail) return 0;
    int ub = t + POP(ALL & ~T & ~X & ~twos);
    if (TTARGET) { if (ub < TTARGET) return 0; }
    else if (ub <= TBEST) return 0;
    int u = LOW(avail); u64 ub_ = 1ULL<<u;
    u64 nu = ADJ[u] & ~T;
    u64 ntwos = twos | (ones & nu);
    u64 nones = ((ones & ~nu) | (nu & ~ones & ~twos)) & ~ub_;
    if (trec(T|ub_, t+1, nones, ntwos, X)) return 1;
    return trec(T, t, ones, twos, X|ub_);
}
// max induced tree; if target>0 returns 1 iff tree>=target exists. roots: mask of roots to use (vertex-transitive: 1)
static int tree_search(int target, u64 roots) {
    TBEST = 0; TTARGET = target; TNODES = 0; TBESTSET = 0;
    for (int r=0;r<N;r++) if ((roots>>r)&1) {
        u64 X = (roots == ALL) ? ((1ULL<<r)-1) : 0; // only exclude smaller roots if all roots used
        if (trec(1ULL<<r, 1, ADJ[r], 0, X)) return 1;
    }
    return target ? 0 : TBEST;
}

// ---------- independence number ----------
static int abest;
static void arec(u64 P, int c) {
    if (!P) { if (c > abest) abest = c; return; }
    if (c + POP(P) <= abest) return;
    // pick vertex of min degree in P: if degree 0 or 1 take it
    int bv=-1, bd=99, mv=-1, md=-1;
    for (u64 q=P;q;q&=q-1){int v=LOW(q);int d=POP(ADJ[v]&P); if(d<bd){bd=d;bv=v;} if(d>md){md=d;mv=v;}}
    if (bd <= 1) { arec(P & ~(ADJ[bv]|(1ULL<<bv)), c+1); return; }
    arec(P & ~(ADJ[mv]|(1ULL<<mv)), c+1);
    arec(P & ~(1ULL<<mv), c);
}
static int alpha(void) { abest = 0; arec(ALL, 0); return abest; }

// ---------- connectivity (max flow, vertex split) ----------
static int local_conn(int s, int t, int cap) {
    // vertex-disjoint s-t paths, s,t nonadjacent; stop at cap
    // node v_in = 2v, v_out = 2v+1 ; flow arrays
    static int fl[128][128];
    int M = 2*N;
    for (int i=0;i<M;i++) for (int j=0;j<M;j++) fl[i][j]=0;
    int flow = 0;
    while (flow < cap) {
        int prev[128]; for (int i=0;i<M;i++) prev[i]=-1;
        int q[128], h=0, tl=0; int src = 2*s+1, snk = 2*t; q[tl++]=src; prev[src]=src;
        while (h<tl && prev[snk]<0) {
            int x=q[h++];
            // residual edges from x
            for (int y=0;y<M;y++) {
                if (prev[y]>=0) continue;
                int c = 0;
                int vx=x/2, vy=y/2;
                if (vx==vy && x==2*vx && y==2*vx+1) c = (vx==s||vx==t)?1000:1; // in->out
                else if (x%2==1 && y%2==0 && ((ADJ[vx]>>vy)&1)) c = 1000; // out->in
                int r = c - fl[x][y] + fl[y][x]*0;
                // residual: capacity minus flow plus reverse flow
                r = c - fl[x][y] + fl[y][x];
                if (r>0) { prev[y]=x; q[tl++]=y; }
            }
        }
        if (prev[snk]<0) break;
        for (int y=snk; y!=src; y=prev[y]) { int x=prev[y]; if (fl[y][x]>0) fl[y][x]--; else fl[x][y]++; }
        flow++;
    }
    return flow;
}
static int kappa(void) {
    int k = N-1;
    for (int s=0;s<N;s++) for (int t=s+1;t<N;t++) if (!((ADJ[s]>>t)&1)) {
        int c = local_conn(s,t,k); if (c<k) k=c;
    }
    return k;
}
static int connected_mask(u64 S) {
    if (!S) return 1;
    u64 seen = 1ULL<<LOW(S), fr = seen;
    while (fr) { u64 nf=0; for(u64 q=fr;q;q&=q-1) nf |= ADJ[LOW(q)]; nf &= S & ~seen; seen|=nf; fr=nf; }
    return seen == S;
}
static int bipartite(void) {
    int col[64]; for(int i=0;i<N;i++)col[i]=-1;
    for (int s=0;s<N;s++) if (col[s]<0) { col[s]=0; int q[64],h=0,t=0; q[t++]=s;
        while(h<t){int x=q[h++]; for(u64 a=ADJ[x];a;a&=a-1){int y=LOW(a); if(col[y]<0){col[y]=1-col[x];q[t++]=y;} else if(col[y]==col[x]) return 0;}}}
    return 1;
}
static int trianglefree(void) {
    for (int u=0;u<N;u++) for (u64 a=ADJ[u]&~((2ULL<<u)-1);a;a&=a-1){int v=LOW(a); if (ADJ[u]&ADJ[v]) return 0;}
    return 1;
}
static void circulant(int n, const int *S, int ns) {
    N=n; ALL=(n==64)?~0ULL:((1ULL<<n)-1);
    for(int i=0;i<n;i++)ADJ[i]=0;
    for(int i=0;i<n;i++) for(int j=0;j<ns;j++){int s=((S[j]%n)+n)%n; int k=(i+s)%n; if(k!=i){ADJ[i]|=1ULL<<k;ADJ[k]|=1ULL<<i;}}
}
