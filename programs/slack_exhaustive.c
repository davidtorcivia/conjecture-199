/* slack_exhaustive.c -- exhaustive check of the statement
 *   "G connected, tree(G) <= kappa(G) + 1 + j  ==>  V(G) is covered by j disjoint paths"
 * on all connected graphs read (graph6, one per line) from stdin.
 * For each graph we compute tree(G) (largest induced tree, by enumerating all vertex
 * subsets), kappa(G) (by enumerating separating sets; kappa(K_n) = n-1) and, when
 * j := max(1, tree - kappa - 1) is relevant, the path cover number pc(G) by a
 * subset dynamic programme.  A violation is a graph with pc(G) > max(1, tree-kappa-1).
 * (j = 1 is Conjecture 199 itself.)  Prints every violation and a summary line.
 * Usage:  geng -c N | ./slack_exhaustive          (N <= 12)
 * Written for the paper (Section "Reformulations and refuted strengthenings"). */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

static int n; static unsigned adj[16];

static int parse_g6(const char *s) {
    n = s[0] - 63; memset(adj, 0, sizeof adj);
    int k = 0; const char *p = s + 1; int bit = 0, cur = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        if (bit == 0) { cur = *p++ - 63; bit = 6; }
        bit--; if ((cur >> bit) & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        k++;
    }
    return n;
}
static int connected(unsigned m) {
    if (!m) return 0;
    unsigned seen = m & (-m), frontier = seen;
    while (frontier) {
        int v = __builtin_ctz(frontier); frontier &= frontier - 1;
        unsigned nb = adj[v] & m & ~seen; seen |= nb; frontier |= nb;
    }
    return seen == m;
}
static int edges_in(unsigned m) {
    int e = 0; for (unsigned t = m; t; t &= t - 1) { int v = __builtin_ctz(t); e += __builtin_popcount(adj[v] & m); }
    return e / 2;
}
static int tree_number(void) {
    int best = 0; unsigned full = (1u << n) - 1;
    for (unsigned m = 1; m <= full; m++) {
        int sz = __builtin_popcount(m); if (sz <= best) continue;
        if (edges_in(m) == sz - 1 && connected(m)) best = sz;
    }
    return best;
}
static int kappa(void) {
    unsigned full = (1u << n) - 1; int best = n - 1;
    for (unsigned a = 0; a <= full; a++) {
        int sz = __builtin_popcount(a); if (sz >= best) continue;
        unsigned rest = full & ~a; if (__builtin_popcount(rest) < 2) continue;
        if (!connected(rest)) best = sz;
    }
    return best;
}
static unsigned char h[1 << 12][12];
static int path_cover(void) {
    unsigned full = (1u << n) - 1;
    for (unsigned m = 0; m <= full; m++) for (int v = 0; v < n; v++) h[m][v] = 255;
    for (int v = 0; v < n; v++) h[1u << v][v] = 1;
    for (unsigned m = 1; m <= full; m++) for (int v = 0; v < n; v++) {
        if (!((m >> v) & 1) || h[m][v] == 255) continue;
        int c = h[m][v];
        for (int u = 0; u < n; u++) if (!((m >> u) & 1)) {
            unsigned m2 = m | (1u << u);
            int c2 = ((adj[v] >> u) & 1) ? c : c + 1;
            if (c2 < h[m2][u]) h[m2][u] = c2;
        }
    }
    int best = 255; for (int v = 0; v < n; v++) if (h[full][v] < best) best = h[full][v];
    return best;
}
int main(void) {
    char line[256]; long count = 0, viol = 0;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0; if (!line[0]) continue;
        parse_g6(line); count++;
        if (n < 2) continue;
        int t = tree_number(), k = kappa();
        int j = t - k - 1; if (j < 1) j = 1;
        if (j >= n) continue;               /* n singleton paths always suffice */
        int pc = path_cover();
        if (pc > j) { viol++; printf("VIOLATION %s n=%d kappa=%d tree=%d j=%d pc=%d\n", line, n, k, t, j, pc); }
    }
    printf("checked %ld graphs, violations %ld\n", count, viol);
    return 0;
}
