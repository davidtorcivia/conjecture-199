/*
 * Standalone exhaustive verifier for the finite 5-element CSP of Theorem Deg-Bound (d_C(x_0) <= 4).
 *
 * Given any graph H with tree(H) <= 5, a longest cycle C, and x_0 outside C with d_C(x_0) >= 5,
 * pick any 5 neighbors Y_0 = {y_0, y_1, y_2, y_3, y_4} in clockwise order on C.
 * Define A_i^+ = {j in [5] : y_i ~ y_j^+}, A_i^- = {j in [5] : y_i ~ y_j^-}, and
 * B = {(i,j) in [5]x[5] : y_i^+ = y_j^- or y_i^+ ~ y_j^-}.
 *
 * Rules R1-R6'' (all hereditary and valid for all cycle lengths |C| >= 2d, including all overlaps):
 *   - Valid set systems: i in A_i^+, |A_i^+| <= 3, |A_i^+ ^ A_j^+| <= 3 (and same for A^-).
 *   - Claim 4 (Note 25): alpha(G^+ U G^-) <= 2.
 *   - R1 (Arc-Barrier): (i,i) in B forbidden if A_i^+ U A_i^- != {i};
 *       (i,j) in B (i != j) forbidden if (A_i^+ U A_i^- U A_j^+ U A_j^-) meets open cw arc (i -> j).
 *   - R2 (Global |Y''| <= 1): at most one i has (i,i) in B.
 *   - R3 (Global Fact A + Generalized Fact A):
 *       (a) if (y,y) not in B: at most one u not in A_y^+ has (u,y) in B, and mirror.
 *       (b) for j != y2 in A_y^- and distinct u1,u2 not in A_y^+: (u1,j),(u2,j) in B => (u1,y2) or (u2,y2) in B, and mirror.
 *   - R4 (Global Fact B + S_{2,2,1} Lock):
 *       (a) if uv not in E(G^+ U G^-) and (u,u),(v,v) not in B: (u,v) in B or (v,u) in B.
 *       (b) if (y,y) not in B, u not in A_y^-, v not in A_y^+, (y,u) in B, (v,y) in B: then (v,u) in B.
 *   - R5 (Exact Konig / K_{1,5} at y): no independent 4-set in B[A_y^+, A_y^-].
 *   - R6' (S_{2,1,1,1} at y_j^- / y_i^+ with x_0): for j in A_y^-, at most two u not in A_y^+ have (u,j) in B, and mirror.
 *   - R6'' (No pendant on an independent 3-set in N_H(y) \ {x_0}):
 *       if S subset (A_y^+)^+ U (A_y^-)^- is an independent 3-set, no vertex of S has a B-neighbor outside N_H(y)
 *       missing the other two vertices of S.
 *
 * Checks ALL pairs (A^+, A^-) modulo ONLY the 5 cyclic rotations of C_5 (zero other symmetry assumptions).
 */
#include <stdio.h>
#include <stdint.h>
#include <string.h>

typedef struct { uint8_t len; uint8_t lit[4]; } Clause;
static Clause cl[16384];
static int ncl, val[25], found, nodes, g_cap = 10000;

static inline void c1(int a) { cl[ncl].len=1; cl[ncl].lit[0]=a; ncl++; }
static inline void c2(int a, int b) { cl[ncl].len=2; cl[ncl].lit[0]=a; cl[ncl].lit[1]=b; ncl++; }
static inline void c3(int a, int b, int c) { cl[ncl].len=3; cl[ncl].lit[0]=a; cl[ncl].lit[1]=b; cl[ncl].lit[2]=c; ncl++; }
static inline void c4(int a, int b, int c, int d) { cl[ncl].len=4; cl[ncl].lit[0]=a; cl[ncl].lit[1]=b; cl[ncl].lit[2]=c; cl[ncl].lit[3]=d; ncl++; }

static int prop(int tr[25], int *tl) {
    int ch = 1;
    while (ch) {
        ch = 0;
        for (int c = 0; c < ncl; c++) {
            int len = cl[c].len, sat = 0, ui = -1, uc = 0;
            for (int k = 0; k < len; k++) {
                int l = cl[c].lit[k], v = l>>1, w = l&1;
                if (val[v] == w) { sat = 1; break; }
                if (val[v] == -1) { uc++; ui = k; }
            }
            if (sat) continue;
            if (uc == 0) return 0;
            if (uc == 1) {
                int l = cl[c].lit[ui];
                val[l>>1] = l&1; tr[(*tl)++] = l>>1; ch = 1;
            }
        }
    }
    return 1;
}

static void solve(void) {
    if (found || ++nodes > g_cap) return;
    int tr[25], tl = 0;
    if (!prop(tr, &tl)) { for (int i=0;i<tl;i++) val[tr[i]]=-1; return; }
    int bv = -1, bl = 99;
    for (int c = 0; c < ncl; c++) {
        int len = cl[c].len, sat = 0, un = 0, uv = -1;
        for (int k = 0; k < len; k++) {
            int l = cl[c].lit[k], v = l>>1, w = l&1;
            if (val[v] == w) { sat = 1; break; }
            if (val[v] == -1) { un++; uv = v; }
        }
        if (!sat && un < bl) { bl = un; bv = uv; }
    }
    if (bv == -1) { found = 1; for (int i=0;i<tl;i++) val[tr[i]]=-1; return; }
    for (int tv = 0; tv <= 1; tv++) {
        val[bv] = tv; solve(); val[bv] = -1;
        if (found || nodes > g_cap) break;
    }
    for (int i=0;i<tl;i++) val[tr[i]]=-1;
}

static int check_rules(int d, const int *ap, const int *am) {
    ncl = 0;
    // R1: Arc-Barrier
    uint32_t forb = 0;
    for (int i = 0; i < d; i++) {
        if ((ap[i] & ~(1<<i)) || (am[i] & ~(1<<i))) forb |= 1u<<(d*i + i);
        for (int j = 0; j < d; j++) if (j != i) {
            int out = (ap[i] | am[i] | ap[j] | am[j]) & ~((1<<i)|(1<<j));
            int L = 0;
            for (int w = 0; w < d; w++) if (w != i && w != j && ((w - i + d) % d) < ((j - i + d) % d)) L |= 1<<w;
            if (out & L) forb |= 1u<<(d*i + j);
        }
    }
    // Fast pre-check: R5 Hall matching against allowed edges (~forb) before building clauses!
    for (int y = 0; y < d; y++) {
        int ps[3], np=0, ms[3], nm=0;
        for (int j=0;j<d;j++) { if ((ap[y]>>j)&1) ps[np++]=j; if ((am[y]>>j)&1) ms[nm++]=j; }
        int need = np + nm - 3;
        if (need <= 0) continue;
        int bm = 0;
        for (int a=0;a<np;a++) for (int b=0;b<nm;b++) if (!((forb>>(d*ps[a]+ms[b]))&1)) {
            if (1>bm) bm=1;
            for (int a2=a+1;a2<np;a2++) for (int b2=0;b2<nm;b2++) if (b2!=b && !((forb>>(d*ps[a2]+ms[b2]))&1)) {
                if (2>bm) bm=2;
                for (int a3=a2+1;a3<np;a3++) for (int b3=0;b3<nm;b3++) if (b3!=b && b3!=b2 && !((forb>>(d*ps[a3]+ms[b3]))&1)) bm=3;
            }
        }
        if (bm < need) return 0;
    }

    for (int e = 0; e < d*d; e++) if ((forb>>e)&1) c1(2*e);

    // R2: Global |Y''| <= 1
    for (int i = 0; i < d; i++) for (int j = i+1; j < d; j++) c2(2*(d*i+i), 2*(d*j+j));

    // R3 (a): Global Fact A
    for (int y = 0; y < d; y++) {
        for (int j1=0;j1<d;j1++) if (!((ap[y]>>j1)&1))
        for (int j2=j1+1;j2<d;j2++) if (!((ap[y]>>j2)&1))
            c3(2*(d*y+y)+1, 2*(d*j1+y), 2*(d*j2+y));
        for (int j1=0;j1<d;j1++) if (!((am[y]>>j1)&1))
        for (int j2=j1+1;j2<d;j2++) if (!((am[y]>>j2)&1))
            c3(2*(d*y+y)+1, 2*(d*y+j1), 2*(d*y+j2));
    }
    // R3 (b): Generalized Fact A (D(2,2) on y_j^- - y and y_i^+ - y)
    for (int y=0;y<d;y++) for (int j=0;j<d;j++) if ((am[y]>>j)&1)
    for (int y2=0;y2<d;y2++) if (y2!=j && ((am[y]>>y2)&1)) {
        for (int u1=0;u1<d;u1++) if (!((ap[y]>>u1)&1))
        for (int u2=u1+1;u2<d;u2++) if (!((ap[y]>>u2)&1))
            c4(2*(d*u1+j), 2*(d*u2+j), 2*(d*u1+y2)+1, 2*(d*u2+y2)+1);
    }
    for (int y=0;y<d;y++) for (int i=0;i<d;i++) if ((ap[y]>>i)&1)
    for (int y2=0;y2<d;y2++) if (y2!=i && ((ap[y]>>y2)&1)) {
        for (int v1=0;v1<d;v1++) if (!((am[y]>>v1)&1))
        for (int v2=v1+1;v2<d;v2++) if (!((am[y]>>v2)&1))
            c4(2*(d*i+v1), 2*(d*i+v2), 2*(d*y2+v1)+1, 2*(d*y2+v2)+1);
    }

    // R4 (a): Global Fact B
    for (int u = 0; u < d; u++) for (int v = u+1; v < d; v++) {
        if (((ap[u]>>v)&1)||((ap[v]>>u)&1)||((am[u]>>v)&1)||((am[v]>>u)&1)) continue;
        c4(2*(d*u+u)+1, 2*(d*v+v)+1, 2*(d*u+v)+1, 2*(d*v+u)+1);
    }
    // R4 (b): S_{2,2,1} Lock
    for (int y = 0; y < d; y++)
    for (int u = 0; u < d; u++) if (u != y && !((am[y]>>u)&1))
    for (int v = 0; v < d; v++) if (v != y && v != u && !((ap[y]>>v)&1))
        c4(2*(d*y+y)+1, 2*(d*y+u), 2*(d*v+y), 2*(d*v+u)+1);

    // R5: Exact Konig / K_{1,5} at y
    for (int y = 0; y < d; y++) {
        int ps[3], np=0, ms[3], nm=0;
        for (int j=0;j<d;j++) { if ((ap[y]>>j)&1) ps[np++]=j; if ((am[y]>>j)&1) ms[nm++]=j; }
        if (nm==3) for (int a=0;a<np;a++) c3(2*(d*ps[a]+ms[0])+1, 2*(d*ps[a]+ms[1])+1, 2*(d*ps[a]+ms[2])+1);
        if (np==3) for (int b=0;b<nm;b++) c3(2*(d*ps[0]+ms[b])+1, 2*(d*ps[1]+ms[b])+1, 2*(d*ps[2]+ms[b])+1);
        if (np>=2 && nm>=2)
            for (int a1=0;a1<np;a1++) for (int a2=a1+1;a2<np;a2++)
            for (int b1=0;b1<nm;b1++) for (int b2=b1+1;b2<nm;b2++)
                c4(2*(d*ps[a1]+ms[b1])+1, 2*(d*ps[a1]+ms[b2])+1, 2*(d*ps[a2]+ms[b1])+1, 2*(d*ps[a2]+ms[b2])+1);
    }

    // R6': S_{2,1,1,1} at y_j^- / y_i^+ with x_0
    for (int j=0;j<d;j++) for (int y=0;y<d;y++) if ((am[y]>>j)&1) {
        int cands[5], nc=0;
        for (int i=0;i<d;i++) if (!((ap[y]>>i)&1)) cands[nc++]=i;
        for (int a=0;a<nc;a++) for (int b=a+1;b<nc;b++) for (int c=b+1;c<nc;c++)
            c3(2*(d*cands[a]+j), 2*(d*cands[b]+j), 2*(d*cands[c]+j));
    }
    for (int i=0;i<d;i++) for (int y=0;y<d;y++) if ((ap[y]>>i)&1) {
        int cands[5], nc=0;
        for (int j=0;j<d;j++) if (!((am[y]>>j)&1)) cands[nc++]=j;
        for (int a=0;a<nc;a++) for (int b=a+1;b<nc;b++) for (int c=b+1;c<nc;c++)
            c3(2*(d*i+cands[a]), 2*(d*i+cands[b]), 2*(d*i+cands[c]));
    }

    // R6'': No pendant on an independent 3-set in N_H(y) \ {x_0}
    for (int y=0;y<d;y++) {
        int ps[3], np=0, ms[3], nm=0;
        for (int j=0;j<d;j++) { if ((ap[y]>>j)&1) ps[np++]=j; if ((am[y]>>j)&1) ms[nm++]=j; }
        if (nm==3) for (int u=0;u<d;u++) if (!((ap[y]>>u)&1)) {
            c3(2*(d*u+ms[0]), 2*(d*u+ms[1])+1, 2*(d*u+ms[2])+1);
            c3(2*(d*u+ms[1]), 2*(d*u+ms[0])+1, 2*(d*u+ms[2])+1);
            c3(2*(d*u+ms[2]), 2*(d*u+ms[0])+1, 2*(d*u+ms[1])+1);
        }
        if (np==3) for (int v=0;v<d;v++) if (!((am[y]>>v)&1)) {
            c3(2*(d*ps[0]+v), 2*(d*ps[1]+v)+1, 2*(d*ps[2]+v)+1);
            c3(2*(d*ps[1]+v), 2*(d*ps[0]+v)+1, 2*(d*ps[2]+v)+1);
            c3(2*(d*ps[2]+v), 2*(d*ps[0]+v)+1, 2*(d*ps[1]+v)+1);
        }
        for (int a=0;a<np;a++) for (int b1=0;b1<nm;b1++) for (int b2=b1+1;b2<nm;b2++) {
            int p0=ps[a], m0=ms[b1], m1=ms[b2];
            for (int v=0;v<d;v++) if (!((am[y]>>v)&1))
                c3(2*(d*p0+m0)+1, 2*(d*p0+m1)+1, 2*(d*p0+v));
            for (int u=0;u<d;u++) if (!((ap[y]>>u)&1)) {
                c4(2*(d*p0+m0)+1, 2*(d*p0+m1)+1, 2*(d*u+m0), 2*(d*u+m1)+1);
                c4(2*(d*p0+m0)+1, 2*(d*p0+m1)+1, 2*(d*u+m1), 2*(d*u+m0)+1);
            }
        }
        for (int a1=0;a1<np;a1++) for (int a2=a1+1;a2<np;a2++) for (int b=0;b<nm;b++) {
            int p0=ps[a1], p1=ps[a2], m0=ms[b];
            for (int u=0;u<d;u++) if (!((ap[y]>>u)&1))
                c3(2*(d*p0+m0)+1, 2*(d*p1+m0)+1, 2*(d*u+m0));
            for (int v=0;v<d;v++) if (!((am[y]>>v)&1)) {
                c4(2*(d*p0+m0)+1, 2*(d*p1+m0)+1, 2*(d*p0+v), 2*(d*p1+v)+1);
                c4(2*(d*p0+m0)+1, 2*(d*p1+m0)+1, 2*(d*p1+v), 2*(d*p0+v)+1);
            }
        }
    }

    for (int i = 0; i < d*d; i++) val[i] = -1;
    found = 0; nodes = 0;
    solve();
    if (found) return 1;
    if (nodes > g_cap) return -1;
    return 0;
}

static int opts5[5][16], nopts5[5], all5[8000][5], nall5 = 0;
static void gen5(int i, int cur[5]) {
    if (i == 5) { memcpy(all5[nall5++], cur, 20); return; }
    for (int o=0;o<nopts5[i];o++) {
        int m=opts5[i][o], ok=1;
        for (int j=0;j<i;j++) if (__builtin_popcount(m^cur[j])>3) { ok=0; break; }
        if (ok) { cur[i]=m; gen5(i+1, cur); }
    }
}

static int is_canon_rot5(const int s[5]) {
    // Check if s is lexicographically minimal among its 5 cyclic shifts
    for (int sh = 1; sh < 5; sh++) {
        int r[5] = {0};
        for (int i = 0; i < 5; i++) {
            int m = s[i], nm = 0;
            for (int j = 0; j < 5; j++) if ((m>>j)&1) nm |= 1<<((j+sh)%5);
            r[(i+sh)%5] = nm;
        }
        for (int i = 0; i < 5; i++) {
            if (r[i] < s[i]) return 0;
            if (r[i] > s[i]) break;
        }
    }
    return 1;
}

static inline int alpha_le_2(const int ap[5], const int am[5]) {
    int adj[5] = {0};
    for (int i=0;i<5;i++) for (int j=0;j<5;j++)
        if (i!=j && (((ap[i]>>j)&1)||((ap[j]>>i)&1)||((am[i]>>j)&1)||((am[j]>>i)&1))) adj[i]|=1<<j;
    for (int a=0;a<5;a++) for (int b=a+1;b<5;b++) if (!((adj[a]>>b)&1))
        for (int c=b+1;c<5;c++) if (!((adj[a]>>c)&1) && !((adj[b]>>c)&1)) return 0;
    return 1;
}

int main(void) {
    // 1. Sanity check on sharp d=4 split graph H_9 (C_8)
    int ap4[4] = {0b1011, 0b0111, 0b1110, 0b1101};
    int am4[4] = {0b0111, 0b1110, 0b1101, 0b1011};
    printf("Sanity check H_9 (d=4, L=8): %d (expected 1)\n", check_rules(4, ap4, am4));

    // 2. Exhaustive d=5 check modulo ONLY C_5 rotation!
    for (int i=0;i<5;i++) {
        nopts5[i]=0;
        for (int m=0;m<32;m++) if (((m>>i)&1) && __builtin_popcount(m)<=3) opts5[i][nopts5[i]++]=m;
    }
    int cur[5]={0}; gen5(0, cur);
    int canon[2000], ncanon = 0;
    for (int i=0;i<nall5;i++) if (is_canon_rot5(all5[i])) canon[ncanon++] = i;
    printf("d=5: total valid A-systems = %d, C_5-canonical = %d\n", nall5, ncanon);

    long long pairs_checked = 0;
    int sols = 0, aborts = 0;
    for (int ia = 0; ia < ncanon; ia++) {
        const int *ap = all5[canon[ia]];
        for (int ib = 0; ib < nall5; ib++) {
            const int *am = all5[ib];
            if (!alpha_le_2(ap, am)) continue;
            pairs_checked++;
            int r = check_rules(5, ap, am);
            if (r == 1) sols++;
            else if (r == -1) aborts++;
        }
    }
    printf("EXHAUSTIVE d=5 RESULT (ALL pairs with alpha(G+ U G-)<=2 [Note 25 Claim 4], mod C_5 only):\n");
    printf("  pairs_checked = %lld, sols = %d, aborts = %d\n", pairs_checked, sols, aborts);
    return (sols == 0 && aborts == 0) ? 0 : 1;
}
