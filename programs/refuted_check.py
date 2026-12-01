#!/usr/bin/env python3
"""refuted_check.py -- brute-force verification of the examples in the paper's
Section "Reformulations and refuted strengthenings" (statements (F1)-(F4)) and of the
example showing that Lemma "completing the neighbourhood of a clique" needs C to be a clique.

Everything is computed by exhaustive search over vertex subsets / Hamiltonian-path DP;
no external libraries.  Run:  python3 refuted_check.py   (about one minute).
"""
from itertools import combinations
import sys

def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v; adj[v] |= 1 << u
    return adj

def connected(adj, m):
    if m == 0: return False
    seen = m & -m; fr = seen
    while fr:
        v = (fr & -fr).bit_length() - 1; fr &= fr - 1
        nb = adj[v] & m & ~seen; seen |= nb; fr |= nb
    return seen == m

def ncomp(adj, m):
    c = 0
    while m:
        seen = m & -m; fr = seen
        while fr:
            v = (fr & -fr).bit_length() - 1; fr &= fr - 1
            nb = adj[v] & m & ~seen; seen |= nb; fr |= nb
        m &= ~seen; c += 1
    return c

def popc(x): return bin(x).count("1")

def edges_in(adj, m):
    e = 0; t = m
    while t:
        v = (t & -t).bit_length() - 1; t &= t - 1
        e += popc(adj[v] & m)
    return e // 2

def tree_number(adj):
    n = len(adj); best = 0
    for m in range(1, 1 << n):
        s = popc(m)
        if s > best and edges_in(adj, m) == s - 1 and connected(adj, m): best = s
    return best

def kappa(adj):
    n = len(adj); full = (1 << n) - 1; best = n - 1
    for a in range(1 << n):
        s = popc(a)
        if s < best and popc(full & ~a) >= 2 and not connected(adj, full & ~a): best = s
    return best

def alpha(adj):
    n = len(adj); best = 0
    for m in range(1 << n):
        s = popc(m)
        if s > best and edges_in(adj, m) == 0: best = s
    return best

def one_tough(adj):
    n = len(adj); full = (1 << n) - 1
    for a in range(1, 1 << n):
        r = full & ~a
        if r and not connected(adj, r) and ncomp(adj, r) > popc(a): return False
    return True

def path_cover(adj, mask=None):
    n = len(adj); full = (1 << n) - 1 if mask is None else mask
    INF = 99; h = {}
    verts = [v for v in range(n) if (full >> v) & 1]
    h = [[INF] * n for _ in range(1 << n)]
    for v in verts: h[1 << v][v] = 1
    for m in range(1, 1 << n):
        if m & ~full: continue
        row = h[m]
        for v in verts:
            c = row[v]
            if c == INF: continue
            for u in verts:
                if (m >> u) & 1: continue
                c2 = c if (adj[v] >> u) & 1 else c + 1
                if c2 < h[m | (1 << u)][u]: h[m | (1 << u)][u] = c2
    return min(h[full][v] for v in verts)

def traceable(adj, mask=None):
    return path_cover(adj, mask) == 1

def hamiltonian(adj):
    n = len(adj)
    # paths starting at 0
    reach = [0] * (1 << n); reach[1] = 1
    for m in range(1, 1 << n):
        if not (m & 1): continue
        r = reach[m]
        while r:
            v = (r & -r).bit_length() - 1; r &= r - 1
            nb = adj[v] & ~m
            while nb:
                u = (nb & -nb).bit_length() - 1; nb &= nb - 1
                reach[m | (1 << u)] |= 1 << u
    return any((reach[(1 << n) - 1] >> v) & 1 and (adj[v] & 1) for v in range(1, n))

def closure(adj, threshold):
    adj = adj[:]; n = len(adj); added = []
    changed = True
    while changed:
        changed = False
        for u, v in combinations(range(n), 2):
            if not (adj[u] >> v) & 1 and popc(adj[u]) + popc(adj[v]) >= threshold:
                adj[u] |= 1 << v; adj[v] |= 1 << u; added.append((u, v)); changed = True
    return adj, added

def report(name, cond, msg):
    print(("OK  " if cond else "FAIL") + "  " + name + ": " + msg)
    if not cond: report.failed = True
report.failed = False

# ---------------- (F1) G_9 and the 15-vertex example ----------------
# hubs 7,8 adjacent; 0,1,2 adjacent to both; 3,4 only to 7; 5,6 only to 8  (graph6 H???Frf)
G9 = graph(9, [(7, 8)] + [(i, 7) for i in (0, 1, 2, 3, 4)] + [(i, 8) for i in (0, 1, 2, 5, 6)])
k, t = kappa(G9), tree_number(G9)
full9 = (1 << 9) - 1
c = ncomp(G9, full9 & ~((1 << 7) | (1 << 8)))
pc = path_cover(G9)
report("F1 G_9", (k, t, c, pc) == (1, 6, 7, 5), f"kappa={k} tree={t} c(G-hubs)={c} pathcover={pc} (j=tree-kappa-1={t-k-1})")

hubs = list(range(5)); E = [(a, b) for a, b in combinations(hubs, 2)]; v = 5
for sub in combinations(hubs, 4):
    for _ in range(2):
        E += [(v, h) for h in sub]; v += 1
G15 = graph(15, E)
k, t = kappa(G15), tree_number(G15)
c = ncomp(G15, ((1 << 15) - 1) & ~0b11111)
pc = path_cover(G15)
report("F1 G_15", (k, t, c, pc) == (4, 9, 10, 5), f"kappa={k} tree={t} c(G-clique)={c} pathcover={pc} (j={t-k-1})")

# ---------------- (F2) K_{kappa,kappa+1}: no path-and-cycles cover with an end on the small side ----
def pc_cover_ends(adj):
    """set of vertices that are an end of the path in some spanning subgraph
    consisting of one path and cycles (a single vertex counts as a path with both ends equal)."""
    n = len(adj); E = [(u, w) for u in range(n) for w in range(u + 1, n) if (adj[u] >> w) & 1]
    ends = set()
    for r in range(len(E) + 1):
        for S in combinations(E, r):
            deg = [0] * n; sub = [0] * n
            for u, w in S:
                deg[u] += 1; deg[w] += 1; sub[u] |= 1 << w; sub[w] |= 1 << u
            if max(deg) > 2: continue
            low = [x for x in range(n) if deg[x] < 2]
            # exactly one path component: vertices of degree <2 lie in one component, which is acyclic
            if not low: continue
            m = (1 << n) - 1; comps = []
            while m:
                seen = m & -m; fr = seen
                while fr:
                    x = (fr & -fr).bit_length() - 1; fr &= fr - 1
                    nb = sub[x] & m & ~seen; seen |= nb; fr |= nb
                m &= ~seen; comps.append(seen)
            pathcomps = [C for C in comps if any((C >> x) & 1 for x in low)]
            if len(pathcomps) != 1: continue
            ends |= {x for x in low if deg[x] <= 1}
    return ends

for kk in (2, 3):
    A = list(range(kk)); B = list(range(kk, 2 * kk + 1))
    Kb = graph(2 * kk + 1, [(a, b) for a in A for b in B])
    k, t = kappa(Kb), tree_number(Kb)
    ends = pc_cover_ends(Kb)
    report(f"F2 K_{{{kk},{kk+1}}}", k == kk and t == kk + 2 and not (ends & set(A)) and ends,
           f"kappa={k} tree={t}; ends of the path occur only at {sorted(ends)} (small side {A})")

# ---------------- (F3) G_13: closure not complete ----------------
# h0..h3 = 0..3 ; a_i = 4+2i, b_i = 5+2i ; c = 12
E = [(i, j) for i, j in combinations(range(4), 2)]
for i in range(4):
    a, b = 4 + 2 * i, 5 + 2 * i
    E.append((a, b))
    for j in range(4):
        if j != i: E += [(a, j), (b, j)]
E += [(12, j) for j in range(4)]
G13 = graph(13, E)
k, t, al = kappa(G13), tree_number(G13), alpha(G13)
cl, added = closure(G13, 13 - 1)
complete = all(popc(x) == 12 for x in cl)
expected = {(min(i, 4 + 2 * i), max(i, 4 + 2 * i)) for i in range(4)} | {(min(i, 5 + 2 * i), max(i, 5 + 2 * i)) for i in range(4)}
report("F3 G_13", (k, t, al) == (3, 5, 5) and not complete and set(added) == expected,
       f"kappa={k} tree={t} alpha={al}; closure (threshold n-1) adds {len(added)} edges {sorted(added)}, complete={complete}")
report("F3 G_13 side facts", traceable(G13) and not hamiltonian(G13) and not one_tough(G13),
       f"traceable={traceable(G13)} hamiltonian={hamiltonian(G13)} 1-tough={one_tough(G13)}")

# ---------------- (F4) split graph, clique rows 9 9 12 12 24 24 (hex) over x1..x6 ----------------
rows = [0x9, 0x9, 0x12, 0x12, 0x24, 0x24]
# clique vertices 0..5, independent vertices 6..11 (bit i of a row = x_{i+1} = vertex 6+i)
E = [(i, j) for i, j in combinations(range(6), 2)]
for u, r in enumerate(rows):
    E += [(u, 6 + i) for i in range(6) if (r >> i) & 1]
GS = graph(12, E)
full = (1 << 12) - 1
k, t = kappa(GS), tree_number(GS)
ntr = not traceable(GS)
del_x = all(traceable(GS, full & ~(1 << x)) for x in range(6, 12))
del_xy = all(not traceable(GS, full & ~(1 << x) & ~(1 << y)) for x in range(6, 12) for y in range(6))
report("F4 split", ntr and del_x and del_xy,
       f"non-traceable={ntr}; G-x traceable for all x in I: {del_x}; G-x-y non-traceable for all x in I, y in K: {del_xy}; kappa={k} tree={t}")

# ---------------- completion lemma needs C to be a clique ----------------
def complete_nbhd(adj, Cmask):
    n = len(adj); N = 0
    for v in range(n):
        if (Cmask >> v) & 1: N |= adj[v]
    N &= ~Cmask
    adj2 = adj[:]
    for u in range(n):
        if (N >> u) & 1: adj2[u] |= N & ~(1 << u)
    return adj2
# the 5-cycle with C = a path on three vertices: completing N(C) = the other two vertices adds a chord
C5 = graph(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
C5b = complete_nbhd(C5, 0b00111)    # C = {0,1,2}, N(C) = {3,4}: already adjacent -> nothing changes
# search for the smallest connected graph and connected non-clique C with tree increasing
found = None
import subprocess
for N in range(3, 8):
    try:
        out = subprocess.run(["/opt/homebrew/bin/geng", "-cq", str(N)], capture_output=True, text=True).stdout.split()
    except FileNotFoundError:
        break
    for g6 in out:
        nn = ord(g6[0]) - 63; bits = []
        for ch in g6[1:]:
            x = ord(ch) - 63; bits += [(x >> (5 - i)) & 1 for i in range(6)]
        E = []; idx = 0
        for j in range(1, nn):
            for i in range(j):
                if bits[idx]: E.append((i, j))
                idx += 1
        adj = graph(nn, E); t0 = tree_number(adj); k0 = kappa(adj)
        for Cm in range(1, 1 << nn):
            if not connected(adj, Cm): continue
            s = popc(Cm)
            if edges_in(adj, Cm) == s * (s - 1) // 2: continue          # skip cliques
            adj2 = complete_nbhd(adj, Cm)
            if tree_number(adj2) > t0:
                found = (g6, nn, E, [v for v in range(nn) if (Cm >> v) & 1], t0, tree_number(adj2), k0); break
        if found: break
    if found: break
report("completion needs a clique", found is not None,
       f"smallest example: graph6 {found[0]}, edges {found[2]}, C={found[3]}, tree {found[4]} -> {found[5]}, kappa={found[6]}" if found else "none found")

# ---------------- sharpness of the degree bound (Lemma lem:k3-deg) ----------------
# split graph: clique y_1..y_4 (1..4); independent x (0), z_1..z_4 (5..8); x ~ all y_i; y_i ~ z_j unless j = i+2 mod 4
E = [(0, i) for i in range(1, 5)] + [(a, b) for a, b in combinations(range(1, 5), 2)]
E += [(1 + i, 5 + j) for i in range(4) for j in range(4) if j != (i + 2) % 4]
G9s = graph(9, E)
sub = [(G9s[v] >> 1) for v in range(1, 9)]          # G9s - x
report("degree bound sharp", tree_number(G9s) == 5 and not hamiltonian(G9s) and hamiltonian(sub),
       f"tree={tree_number(G9s)} hamiltonian={hamiltonian(G9s)} G-x hamiltonian={hamiltonian(sub)} d(x)=4")

print("ALL CHECKS PASSED" if not report.failed else "SOME CHECK FAILED")
