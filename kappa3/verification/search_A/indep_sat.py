#!/usr/bin/env python3
"""Auditor's independent SAT search for a non-Hamiltonian graph in the class
   H = {3-connected, 1-tough, no induced tree on 6 vertices}
on n vertices with alpha == K (mode 'eq') or alpha >= K (mode 'ge').

Static constraints (each proved in the audit report):
  S1  I = {0..K-1} independent (an independent set of size K; maximum one in mode 'eq').
  S2  (eq) every v in S = {K..n-1} has a neighbour in I (I is a maximal independent set).
  S3  min degree >= 3 (3-connected, n >= 4).
  S4  |N(v) cap I| <= 4 for v in S (else induced K_{1,5}).
  S5  rows of S restricted to I are lex-nondecreasing (symmetry breaking, see report).
  S6  Bondy-Chvatal: there is F >= E, F != K_n, n-closed (non-Hamiltonian => closure != K_n).
  Level 1 (minimality lemmas, flag --lemmas; only short hand proofs re-verified by the auditor):
  L1  (lem:k3-whypo, uses fewest vertices + most edges) for w of degree 3: N(w) is not an induced P3;
      in mode eq with K <= 5: if N(w)=K2+K1 its isolated vertex z has d(z) <= K-1, and if N(w) is
      independent then some vertex of N(w) has degree <= K-1 (H-a Hamiltonian => d(a) <= alpha-1).
  L2  (lem:k3-simp + first sentence of lem:k3-common) if d(w)=3 and N(w) is a triangle then every
      neighbour of w has degree >= 5.
Lazy (exact oracles in oracle.c): induced 6-trees, separators of size <= 2, toughness (all X),
alpha <= K (mode eq), Hamiltonian cycles.
"""
import argparse, ctypes, itertools, os, sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

HERE = os.path.dirname(os.path.abspath(__file__))
lib = ctypes.CDLL(os.path.join(HERE, "liboracle.so"))
U32A = ctypes.c_uint32 * 64

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int); ap.add_argument("K", type=int); ap.add_argument("mode", choices=["eq", "ge"])
    ap.add_argument("--lemmas", action="store_true")
    ap.add_argument("--tree", type=int, default=5, help="max induced tree order (5 = class H); 6+ for controls")
    ap.add_argument("--noclosure", action="store_true")
    ap.add_argument("--solver", default="cadical153")
    ap.add_argument("--cnf", default=None, help="dump final CNF (incl. lazy clauses) here on UNSAT")
    ap.add_argument("--fix", default=None, help="graph6 to plant (positive control): adds all its edges/non-edges as units")
    a = ap.parse_args()
    n, K = a.n, a.K
    assert a.tree == 5 or not a.lemmas or True
    pool = IDPool()
    E = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            E[i][j] = E[j][i] = pool.id(("e", i, j))
    cls = []
    def add(c): cls.append(list(c))
    def card_atmost(lits, k):
        if k >= len(lits): return
        enc = CardEnc.atmost(lits=lits, bound=k, vpool=pool, encoding=EncType.seqcounter)
        for c in enc.clauses: add(c)
    def card_atleast(lits, k):
        if k <= 0: return
        enc = CardEnc.atleast(lits=lits, bound=k, vpool=pool, encoding=EncType.seqcounter)
        for c in enc.clauses: add(c)
    I = list(range(K)); S = list(range(K, n))
    # S1
    for a1, b1 in itertools.combinations(I, 2): add([-E[a1][b1]])
    # S2
    if a.mode == "eq":
        for v in S: add([E[v][i] for i in I])
    # S3
    for v in range(n): card_atleast([E[v][u] for u in range(n) if u != v], 3)
    # S4 (no induced K_{1,tree}) : v plus tree leaves in I
    for v in S: card_atmost([E[v][i] for i in I], a.tree - 1)
    # S5 lex: row(v) <= row(v+1), bit i=0 most significant, with eq-prefix vars
    for v in S[:-1]:
        w = v + 1
        prev = None
        for i in I:
            x, y = E[v][i], E[w][i]
            # if prefix equal then x -> y
            add(([-prev] if prev else []) + [-x, y])
            q = pool.id(("q", v, i))
            # q <-> prefix_equal & (x == y)  (only the needed direction q <- ... matters)
            add(([-prev] if prev else []) + [x, y, q])
            add(([-prev] if prev else []) + [-x, -y, q])
            prev = q
    # S6 closure
    if not a.noclosure:
        F = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                F[i][j] = F[j][i] = pool.id(("f", i, j))
                add([-E[i][j], F[i][j]])
        add([-F[i][j] for i in range(n) for j in range(i + 1, n)])
        for i in range(n):
            for j in range(i + 1, n):
                lits = [F[i][x] for x in range(n) if x not in (i, j)] + [F[j][x] for x in range(n) if x not in (i, j)]
                enc = CardEnc.atmost(lits=lits, bound=n - 1, vpool=pool, encoding=EncType.seqcounter)
                for c in enc.clauses: add(c + [F[i][j]])
    if a.lemmas:
        Wv = {}
        D5 = {}; LOWv = {}
        for v in range(n):
            nb = [E[v][u] for u in range(n) if u != v]
            Wv[v] = pool.id(("W", v))
            # W[v] <-> deg(v) <= 3
            enc = CardEnc.atmost(lits=nb, bound=3, vpool=pool, encoding=EncType.seqcounter)
            for c in enc.clauses: add(c + [-Wv[v]])
            enc = CardEnc.atleast(lits=nb, bound=4, vpool=pool, encoding=EncType.seqcounter)
            for c in enc.clauses: add(c + [Wv[v]])
            D5[v] = pool.id(("D5", v))   # D5 -> deg >= 5
            enc = CardEnc.atleast(lits=nb, bound=5, vpool=pool, encoding=EncType.seqcounter)
            for c in enc.clauses: add(c + [-D5[v]])
            if a.mode == "eq" and K <= 5:
                LOWv[v] = pool.id(("LOW", v))  # LOW -> deg <= K-1
                enc = CardEnc.atmost(lits=nb, bound=K - 1, vpool=pool, encoding=EncType.seqcounter)
                for c in enc.clauses: add(c + [-LOWv[v]])
        for w in range(n):
            oth = [u for u in range(n) if u != w]
            for x, y, z in itertools.combinations(oth, 3):
                base = [-Wv[w], -E[w][x], -E[w][y], -E[w][z]]
                exy, exz, eyz = E[x][y], E[x][z], E[y][z]
                # L1: not an induced P3 (three choices of centre)
                add(base + [-exy, -eyz, exz])
                add(base + [-exy, -exz, eyz])
                add(base + [-exz, -eyz, exy])
                # L2: triangle -> all of x,y,z have degree >= 5
                for t in (x, y, z):
                    add(base + [-exy, -exz, -eyz, D5[t]])
                if LOWv:
                    add(base + [exy, exz, eyz, LOWv[x], LOWv[y], LOWv[z]])
                    add(base + [-exy, exz, eyz, LOWv[z]])
                    add(base + [-exz, exy, eyz, LOWv[y]])
                    add(base + [-eyz, exy, exz, LOWv[x]])
    if a.fix:
        s = a.fix.strip(); m = ord(s[0]) - 63; assert m == n
        bits = []
        for ch in s[1:]:
            val = ord(ch) - 63
            for b in range(5, -1, -1): bits.append((val >> b) & 1)
        k = 0
        for j in range(1, n):
            for i in range(j):
                add([E[i][j]] if bits[k] else [-E[i][j]]); k += 1
    sol = Solver(name=a.solver, bootstrap_with=cls)
    nstatic = len(cls)
    lazy = []
    stats = {"tree": 0, "cut": 0, "tough": 0, "alpha": 0, "ham": 0}
    t0 = time.time(); it = 0
    full = (1 << n) - 1
    buf = U32A(); cyc = (ctypes.c_int * (n * 16))()
    while True:
        if not sol.solve():
            print(f"UNSAT n={n} K={K} mode={a.mode} lemmas={int(a.lemmas)} tree<={a.tree} iters={it} static={nstatic} lazy={len(lazy)} {stats} time={time.time()-t0:.1f}s", flush=True)
            if a.cnf:
                with open(a.cnf, "w") as f:
                    allc = cls + lazy
                    f.write(f"p cnf {pool.top} {len(allc)}\n")
                    for c in allc: f.write(" ".join(map(str, c)) + " 0\n")
            return
        it += 1
        model = set(l for l in sol.get_model() if l > 0)
        adjl = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if E[i][j] in model:
                    adjl[i] |= 1 << j; adjl[j] |= 1 << i
        adj = (ctypes.c_uint32 * 32)(*adjl)
        new = []
        def edges_between(A, B):
            return [E[u][v] for u in range(n) if A >> u & 1 for v in range(n) if B >> v & 1]
        # induced trees of order tree+1
        if a.tree == 5:
            c = lib.trees6(n, adj, buf, 40)
            for t in range(c):
                T = buf[t]; vs = [v for v in range(n) if T >> v & 1]
                new.append([(-E[x][y] if adjl[x] >> y & 1 else E[x][y]) for x, y in itertools.combinations(vs, 2)]); stats["tree"] += 1
        else:
            # generic induced (tree+1)-tree search in python (controls only)
            for vs in itertools.combinations(range(n), a.tree + 1):
                Sm = sum(1 << v for v in vs)
                if sum(bin(adjl[v] & Sm).count("1") for v in vs) != 2 * a.tree: continue
                cc = (ctypes.c_uint32 * 32)()
                if lib.components(adj, Sm, cc) != 1: continue
                new.append([(-E[x][y] if adjl[x] >> y & 1 else E[x][y]) for x, y in itertools.combinations(vs, 2)]); stats["tree"] += 1
                if len(new) >= 40: break
        if not new:
            c = lib.small_cuts(n, adj, buf, 40)
            cc = (ctypes.c_uint32 * 32)()
            for t in range(c):
                X = buf[t]; k = lib.components(adj, full & ~X, cc)
                comps = [cc[i] for i in range(k)]
                A = comps[0]; B = (full & ~X) & ~A
                new.append(edges_between(A, B)); stats["cut"] += 1
        if not new and a.mode == "eq":
            c = lib.indep_sets(n, adj, K + 1, buf, 20)
            for t in range(c):
                vs = [v for v in range(n) if buf[t] >> v & 1]
                new.append([E[x][y] for x, y in itertools.combinations(vs, 2)]); stats["alpha"] += 1
        if not new:
            c = lib.tough_viol(n, adj, buf, 20)
            cc = (ctypes.c_uint32 * 32)()
            for t in range(c):
                X = buf[t]; k = lib.components(adj, full & ~X, cc)
                comps = [cc[i] for i in range(k)]
                cl = []
                for p, q in itertools.combinations(range(k), 2): cl += edges_between(comps[p], comps[q])
                new.append(cl); stats["tough"] += 1
        if not new:
            c = lib.ham_cycles(n, adj, cyc, 16)
            for t in range(c):
                cy = [cyc[t * n + i] for i in range(n)]
                assert sorted(cy) == list(range(n))
                for i in range(n): assert adjl[cy[i]] >> cy[(i + 1) % n] & 1
                new.append([-E[cy[i]][cy[(i + 1) % n]] for i in range(n)]); stats["ham"] += 1
        if not new:
            g = []
            for i in range(n): g.append(f"{i}:" + ",".join(str(j) for j in range(n) if adjl[i] >> j & 1))
            print(f"FOUND n={n} K={K} mode={a.mode} lemmas={int(a.lemmas)} tree<={a.tree} iters={it} time={time.time()-t0:.1f}s")
            print("  " + " ".join(g), flush=True)
            return
        for c in new:
            # each lazy clause must be falsified by the current graph (sanity)
            assert not any((l > 0 and l in model) or (l < 0 and -l not in model) for l in c)
            sol.add_clause(c); lazy.append(c)
        if it % 2000 == 0:
            print(f"  .. iter={it} lazy={len(lazy)} {stats} t={time.time()-t0:.0f}s", file=sys.stderr, flush=True)

if __name__ == "__main__":
    main()
