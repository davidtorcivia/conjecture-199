// Independent plain filter (auditor's own code): reads graph6 from stdin (n <= 16).
// For each graph: Hamiltonicity (DFS w/ limit, then exact Held-Karp DP); for non-Hamiltonian
// graphs: exact 3-connectivity, exact 1-toughness (all vertex subsets), exact induced-6-tree test.
// Prints counts: total, nonham, nonham&3conn, nonham&3conn&tough, nonham&3conn&tough&notree6 (= members of
// H that are non-Hamiltonian), and those graphs themselves (graph6) with tag.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int n;
static uint32_t adj[32];
static uint32_t FULL;

static uint32_t comp_of(uint32_t start, uint32_t mask) {
    uint32_t seen = start, fr = start;
    while (fr) {
        int v = __builtin_ctz(fr); fr &= fr - 1;
        uint32_t nb = adj[v] & mask & ~seen;
        seen |= nb; fr |= nb;
    }
    return seen;
}
static int ncomp(uint32_t mask) {
    int c = 0;
    while (mask) { uint32_t s = mask & -mask; uint32_t cc = comp_of(s, mask); mask &= ~cc; c++; }
    return c;
}

// DFS Hamiltonian cycle search from vertex 0 with node limit
static long nodes;
static int dfs(int v, uint32_t vis, int cnt) {
    if (++nodes > 200000) return -1;
    if (cnt == n) return (adj[v] & 1u) ? 1 : 0;
    uint32_t c = adj[v] & ~vis;
    while (c) {
        int u = __builtin_ctz(c); c &= c - 1;
        int r = dfs(u, vis | (1u << u), cnt + 1);
        if (r != 0) return r;
    }
    return 0;
}
static uint32_t *dp;
static int ham_dp(void) {
    // dp[m] (m contains vertex 0) = set of end vertices of paths starting at 0 covering m
    uint32_t N = 1u << n;
    memset(dp, 0, N * sizeof(uint32_t));
    dp[1] = 1;
    for (uint32_t m = 3; m < N; m += 2) {
        uint32_t e = 0, mm = m & ~1u;
        while (mm) {
            uint32_t vb = mm & -mm; mm ^= vb;
            int v = __builtin_ctz(vb);
            if (dp[m ^ vb] & adj[v]) e |= vb;
        }
        dp[m] = e;
    }
    return (dp[N - 1] & adj[0]) != 0;
}
static int is_ham(void) {
    nodes = 0;
    int r = dfs(0, 1u, 1);
    if (r >= 0) return r;
    return ham_dp();
}
static int is_3conn(void) {
    if (n < 4) return 0;
    for (int a = 0; a < n; a++) {
        if (ncomp(FULL & ~(1u << a)) != 1) return 0;
        for (int b = a + 1; b < n; b++)
            if (ncomp(FULL & ~(1u << a) & ~(1u << b)) != 1) return 0;
    }
    return 1;
}
static int is_tough(void) {
    // c(G - X) <= |X| for all X with G - X disconnected
    for (uint32_t X = 1; X < FULL; X++) {
        int k = __builtin_popcount(X);
        int c = ncomp(FULL & ~X);
        if (c > 1 && c > k) return 0;
    }
    return 1;
}
// induced trees: does an induced tree on 6 vertices exist? (enumerate connected induced subgraphs by growth)
static int found6;
static void grow(uint32_t T, int sz, uint32_t forb) {
    if (found6) return;
    if (sz == 6) { found6 = 1; return; }
    // candidates: vertices outside T with exactly one neighbour in T
    for (int v = 0; v < n && !found6; v++) {
        if ((T >> v & 1) || (forb >> v & 1)) continue;
        if (__builtin_popcount(adj[v] & T) == 1) {
            grow(T | (1u << v), sz + 1, forb);
            forb |= 1u << v;
        }
    }
}
static int has_tree6_bruteforce(void) {
    // brute force over all 6-subsets: induced, 5 edges, connected
    int idx[6];
    for (idx[0] = 0; idx[0] < n; idx[0]++)
    for (idx[1] = idx[0]+1; idx[1] < n; idx[1]++)
    for (idx[2] = idx[1]+1; idx[2] < n; idx[2]++)
    for (idx[3] = idx[2]+1; idx[3] < n; idx[3]++)
    for (idx[4] = idx[3]+1; idx[4] < n; idx[4]++)
    for (idx[5] = idx[4]+1; idx[5] < n; idx[5]++) {
        uint32_t S = 0; for (int i = 0; i < 6; i++) S |= 1u << idx[i];
        int e = 0; for (int i = 0; i < 6; i++) e += __builtin_popcount(adj[idx[i]] & S);
        if (e != 10) continue;
        if (comp_of(1u << idx[0], S) == S) return 1;
    }
    return 0;
}
static int parse_g6(const char *s) {
    n = s[0] - 63;
    if (n > 26) return -1;
    memset(adj, 0, sizeof adj);
    int k = 0; const char *p = s + 1; int bit = 5; int val = *p - 63;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bit < 0) { p++; val = *p - 63; bit = 5; }
            if ((val >> bit) & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
            bit--; k++;
        }
    FULL = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
    return n;
}
int main(int argc, char **argv) {
    char line[256];
    long tot = 0, nonham = 0, c3 = 0, tough = 0, inH = 0, mind3fail = 0;
    dp = malloc(sizeof(uint32_t) << 20);
    int crosscheck = argc > 1 && atoi(argv[1]) == 1;
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '>') continue;
        line[strcspn(line, "\r\n")] = 0;
        if (parse_g6(line) < 0) continue;
        tot++;
        int okdeg = 1; for (int v = 0; v < n; v++) if (__builtin_popcount(adj[v]) < 3) okdeg = 0;
        if (!okdeg) { mind3fail++; continue; }
        if (is_ham()) continue;
        nonham++;
        if (!is_3conn()) continue;
        c3++;
        if (!is_tough()) continue;
        tough++;
        found6 = 0;
        for (int s = 0; s < n && !found6; s++) grow(1u << s, 1, (1u << s) - 1);
        int t6 = found6;
        int t6b = has_tree6_bruteforce();
        if (t6 != t6b) { fprintf(stderr, "TREE MISMATCH %s\n", line); }
        printf("NONHAM_3CONN_TOUGH tree6=%d %s\n", t6b, line);
        if (!t6b) { inH++; printf("IN_H_NONHAM %s\n", line); }
    }
    printf("SUMMARY total=%ld mindeg_fail=%ld nonham=%ld nonham3conn=%ld nonham3conntough=%ld in_H_nonham=%ld\n",
           tot, mind3fail, nonham, c3, tough, inH);
    return 0;
}
