#!/usr/bin/env python3
r"""
Verification script for the two finite 5-tree mask claims in Neon Note 62:
  1. For every induced 5-vertex tree T in {K_{1,4}, D(2,1), P_5} in a graph H
     with tree(H) <= 5, every independent set I satisfies |I cap N_H[T]| <= 6.
  2. For any three distinct vertices q1, q2, q3 in A_0(T) := V(H) \ N_H[T] with
     s_i in N(q_i) (disjoint neighborhoods inside S(T)), the induced 11-vertex
     subgraph on T u {s1, s2, s3, q1, q2, q3} with {s1, s2, s3} independent
     ALWAYS contains an induced 6-vertex tree. Hence in Core + Petals, r <= 2
     and t <= 2, giving a_W <= 32, |V(H)| <= 154, and alpha(H) <= 42
     (and in Case NS, a_W <= 4, |V(H)| <= 42, alpha(H) <= 14).

Pure Python 3.10+, zero external dependencies, runs in < 1 second.
"""

from itertools import combinations

FIVE_TREES = [
    ("K1,4",   [(0, 1), (0, 2), (0, 3), (0, 4)]),
    ("D(2,1)", [(0, 1), (0, 2), (0, 3), (3, 4)]),
    ("P5",     [(0, 1), (1, 2), (2, 3), (3, 4)]),
]


def add_edge(adj, u, v):
    adj[u] |= 1 << v
    adj[v] |= 1 << u


def has_tree6(adj, n):
    """Return True iff graph (adj, n) contains an induced 6-vertex tree."""
    for sub in combinations(range(n), 6):
        mask = 0
        for x in sub:
            mask |= 1 << x
        if sum((adj[x] & mask).bit_count() for x in sub) != 10:
            continue
        vis = 1 << sub[0]
        q = [sub[0]]
        while q:
            cur = q.pop()
            nb = adj[cur] & mask & ~vis
            while nb:
                lsb = nb & -nb
                vis |= lsb
                q.append(lsb.bit_length() - 1)
                nb ^= lsb
        if vis == mask:
            return True
    return False


def has_tree6_with(adj, nv):
    """Return True iff graph on 0..nv contains an induced 6-tree using nv."""
    for sub5 in combinations(range(nv), 5):
        mask = 1 << nv
        for x in sub5:
            mask |= 1 << x
        edges = (adj[nv] & mask).bit_count()
        for x in sub5:
            edges += (adj[x] & mask).bit_count()
        if edges != 10:
            continue
        vis = 1 << nv
        q = [nv]
        while q:
            cur = q.pop()
            nb = adj[cur] & mask & ~vis
            while nb:
                lsb = nb & -nb
                vis |= lsb
                q.append(lsb.bit_length() - 1)
                nb ^= lsb
        if vis == mask:
            return True
    return False


def m2l(m):
    return [i for i in range(5) if (m >> i) & 1]


def verify_max_indep_in_closed_nbhd():
    print("=== 1. Exact max |I cap N_H[T]| for each 5-tree T ===")
    for tname, tedges in FIVE_TREES:
        t_adj = [0] * 5
        for u, v in tedges:
            add_edge(t_adj, u, v)
        best = 0
        best_ex = None
        for it_mask in range(32):
            if any(((it_mask >> i) & 1) and (t_adj[i] & it_mask) for i in range(5)):
                continue
            k = it_mask.bit_count()
            rem = (~it_mask) & 31
            cand = []
            for m in range(1, 32):
                if (m & ~rem) == 0 and m.bit_count() >= 2:
                    adj = t_adj[:] + [0]
                    for i in range(5):
                        if (m >> i) & 1:
                            add_edge(adj, 5, i)
                    if not has_tree6(adj, 6):
                        cand.append(m)
            deg = [0] * 5
            chosen = []

            def bt(idx):
                nonlocal best, best_ex
                if k + len(chosen) > best:
                    best = k + len(chosen)
                    best_ex = (it_mask, chosen[:])
                rem_cap = sum(4 - deg[i] for i in range(5) if not ((it_mask >> i) & 1))
                if k + len(chosen) + rem_cap // 2 <= best:
                    return
                for j in range(idx, len(cand)):
                    m = cand[j]
                    if any(((m >> i) & 1) and deg[i] >= 4 for i in range(5)):
                        continue
                    nv = 5 + len(chosen)
                    adj = t_adj[:] + [0] * (len(chosen) + 1)
                    for p, pm in enumerate(chosen):
                        for i in range(5):
                            if (pm >> i) & 1:
                                add_edge(adj, 5 + p, i)
                    for i in range(5):
                        if (m >> i) & 1:
                            add_edge(adj, nv, i)
                    if not has_tree6_with(adj, nv):
                        for i in range(5):
                            if (m >> i) & 1:
                                deg[i] += 1
                        chosen.append(m)
                        bt(j)
                        chosen.pop()
                        for i in range(5):
                            if (m >> i) & 1:
                                deg[i] -= 1

            bt(0)
        assert best == 6, f"Expected 6 for {tname}, got {best}"
        print(
            f"  {tname:6s}: max |I cap N_H[T]| = {best} "
            f"(sharp ex: I_T={m2l(best_ex[0])}, I_S={[m2l(m) for m in best_ex[1]]})"
        )


def verify_nonadj_petal_masks():
    print("\n=== 2. Non-adjacent surviving masks across distinct petals q1 != q2 != q3 in A_0(T) ===")
    for tname, tedges in FIVE_TREES:
        surv = []
        for m in range(1, 32):
            adj = [0] * 7
            for u, v in tedges:
                add_edge(adj, u, v)
            for i in range(5):
                if (m >> i) & 1:
                    add_edge(adj, 5, i)
            add_edge(adj, 5, 6)
            if not has_tree6(adj, 7):
                surv.append(m)

        nonadj = set()
        for m1 in surv:
            for m2 in surv:
                adj = [0] * 9
                for u, v in tedges:
                    add_edge(adj, u, v)
                for i in range(5):
                    if (m1 >> i) & 1:
                        add_edge(adj, 5, i)
                    if (m2 >> i) & 1:
                        add_edge(adj, 6, i)
                add_edge(adj, 5, 7)
                add_edge(adj, 6, 8)
                if not has_tree6(adj, 9):
                    nonadj.add((m1, m2))

        triples = []
        for i, m1 in enumerate(surv):
            for j in range(i, len(surv)):
                m2 = surv[j]
                if (m1, m2) not in nonadj:
                    continue
                for k in range(j, len(surv)):
                    m3 = surv[k]
                    if (m1, m3) in nonadj and (m2, m3) in nonadj:
                        adj = [0] * 11
                        for u, v in tedges:
                            add_edge(adj, u, v)
                        for idx, mm in enumerate([m1, m2, m3]):
                            s_v = 5 + idx
                            q_v = 8 + idx
                            add_edge(adj, s_v, q_v)
                            for b in range(5):
                                if (mm >> b) & 1:
                                    add_edge(adj, s_v, b)
                        if not has_tree6(adj, 11):
                            triples.append((m2l(m1), m2l(m2), m2l(m3)))

        assert len(triples) == 0, f"Unexpected non-adjacent triple for {tname}: {triples}"
        pairs_disp = sorted((m2l(a), m2l(b)) for a, b in nonadj if a <= b)
        print(f"  {tname:6s}: {len(surv)} surviving masks; non-adj pairs = {pairs_disp}; valid non-adj triples = 0")


if __name__ == "__main__":
    verify_max_indep_in_closed_nbhd()
    verify_nonadj_petal_masks()
    print("\nALL CHECKS PASSED.")
