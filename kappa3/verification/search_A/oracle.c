// Auditor's independent exact graph oracles (n <= 24), used via ctypes from indep_sat.py.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static uint32_t comp_of(const uint32_t *adj, uint32_t start, uint32_t mask) {
    uint32_t seen = start, fr = start;
    while (fr) {
        int v = __builtin_ctz(fr); fr &= fr - 1;
        uint32_t nb = adj[v] & mask & ~seen;
        seen |= nb; fr |= nb;
    }
    return seen;
}
// components of mask -> out (returns count)
int components(const uint32_t *adj, uint32_t mask, uint32_t *out) {
    int c = 0;
    while (mask) { uint32_t s = mask & -mask; uint32_t cc = comp_of(adj, s, mask); out[c++] = cc; mask &= ~cc; }
    return c;
}

// --- induced trees on 6 vertices: exhaustive over all 6-subsets; returns up to maxout masks
int trees6(int n, const uint32_t *adj, uint32_t *out, int maxout) {
    int cnt = 0; int id[6];
    for (id[0] = 0; id[0] < n; id[0]++)
    for (id[1] = id[0]+1; id[1] < n; id[1]++)
    for (id[2] = id[1]+1; id[2] < n; id[2]++)
    for (id[3] = id[2]+1; id[3] < n; id[3]++)
    for (id[4] = id[3]+1; id[4] < n; id[4]++)
    for (id[5] = id[4]+1; id[5] < n; id[5]++) {
        uint32_t S = 0; for (int i = 0; i < 6; i++) S |= 1u << id[i];
        int e = 0; for (int i = 0; i < 6; i++) e += __builtin_popcount(adj[id[i]] & S);
        if (e != 10) continue;
        if (comp_of(adj, 1u << id[0], S) != S) continue;
        out[cnt++] = S;
        if (cnt >= maxout) return cnt;
    }
    return cnt;
}

// --- separating sets of size <= 2: returns number found (each as X mask) up to maxout
int small_cuts(int n, const uint32_t *adj, uint32_t *out, int maxout) {
    uint32_t full = (1u << n) - 1; int cnt = 0; uint32_t cs[32];
    if (components(adj, full, cs) > 1) { out[cnt++] = 0; return cnt; }
    for (int a = 0; a < n; a++) {
        uint32_t r = full & ~(1u << a);
        if (components(adj, r, cs) > 1) { out[cnt++] = 1u << a; if (cnt >= maxout) return cnt; continue; }
        for (int b = a + 1; b < n; b++) {
            uint32_t r2 = r & ~(1u << b);
            if (components(adj, r2, cs) > 1) { out[cnt++] = (1u << a) | (1u << b); if (cnt >= maxout) return cnt; }
        }
    }
    return cnt;
}

// --- toughness: all X (nonempty, proper) with c(G-X) > |X|; returns up to maxout
int tough_viol(int n, const uint32_t *adj, uint32_t *out, int maxout) {
    uint32_t full = (1u << n) - 1; int cnt = 0; uint32_t cs[32];
    for (uint32_t X = 1; X < full; X++) {
        int k = __builtin_popcount(X);
        if (k > n / 2) continue; // c(G-X) <= n-k < k+1 when k >= n/2 ... (n-k > k needed)
        int c = components(adj, full & ~X, cs);
        if (c > k) { out[cnt++] = X; if (cnt >= maxout) return cnt; }
    }
    return cnt;
}

// --- independent sets of a given size (up to maxout)
static int ind_cnt, ind_max, ind_n; static uint32_t *ind_out; static const uint32_t *ind_adj;
static void ind_rec(uint32_t cur, int sz, int start, int target) {
    if (ind_cnt >= ind_max) return;
    if (sz == target) { ind_out[ind_cnt++] = cur; return; }
    for (int v = start; v < ind_n && ind_cnt < ind_max; v++) {
        if (ind_adj[v] & cur) continue;
        ind_rec(cur | (1u << v), sz + 1, v + 1, target);
    }
}
int indep_sets(int n, const uint32_t *adj, int size, uint32_t *out, int maxout) {
    ind_cnt = 0; ind_max = maxout; ind_n = n; ind_out = out; ind_adj = adj;
    ind_rec(0, 0, 0, size);
    return ind_cnt;
}

// --- Hamiltonian cycles via Held-Karp DP; writes up to maxout cycles (n entries each) into out.
// returns number of cycles written (0 iff non-Hamiltonian).
static uint32_t *dp = 0; static int dpn = -1;
int ham_cycles(int n, const uint32_t *adj, int *out, int maxout) {
    uint32_t N = 1u << n, full = N - 1;
    if (dpn != n) { free(dp); dp = (uint32_t *)malloc(sizeof(uint32_t) * N); dpn = n; }
    memset(dp, 0, sizeof(uint32_t) * N);
    dp[1] = 1;
    for (uint32_t m = 3; m < N; m += 2) {
        uint32_t e = 0, mm = m & ~1u;
        while (mm) { uint32_t vb = mm & -mm; mm ^= vb; int v = __builtin_ctz(vb); if (dp[m ^ vb] & adj[v]) e |= vb; }
        dp[m] = e;
    }
    uint32_t ends = dp[full] & adj[0];
    int cnt = 0;
    while (ends && cnt < maxout) {
        int v = __builtin_ctz(ends); ends &= ends - 1;
        uint32_t m = full; int *cyc = out + cnt * n; int k = 0; cyc[k++] = v;
        while (m != 1) {
            m ^= (1u << v);
            uint32_t cc = dp[m] & adj[v];
            v = (cnt & 1) ? (31 - __builtin_clz(cc)) : __builtin_ctz(cc);
            cyc[k++] = v;
        }
        cnt++;
    }
    return cnt;
}
