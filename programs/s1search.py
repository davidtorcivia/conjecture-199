# Target lemma: G split (clique K of size k, independent I of size m <= k), G non-traceable, G - x traceable for every x in I
#   ==>  G - x0 - y0 traceable for some x0 in I, y0 in K   (equivalently: the dummy graph has circumference 2(k+1) - 2).
# Random search for counterexamples at sizes beyond the exhaustive range.  rows[u] = bitmask over I of the neighbours of clique vertex u.
import sys, random
def traceable(rows, k, m, skipx=-1, skipy=-1):
    us = [u for u in range(k) if u != skipy]; xs = [x for x in range(m) if x != skipx]
    kk, mm = len(us), len(xs); n = kk + mm
    adj = [0] * n; cl = (1 << kk) - 1
    for i, u in enumerate(us):
        a = cl & ~(1 << i)
        for j, x in enumerate(xs):
            if rows[u] >> x & 1: a |= 1 << (kk + j); adj[kk + j] |= 1 << i
        adj[i] = a
    full = (1 << n) - 1
    if mm > kk + 1: return False
    reach = [0] * (1 << n)
    for v in range(n): reach[1 << v] = 1 << v
    for S in range(1, full):
        r = reach[S]
        if not r: continue
        nb = 0
        while r:
            v = (r & -r).bit_length() - 1; r &= r - 1; nb |= adj[v]
        nb &= ~S
        while nb:
            b = nb & -nb; nb ^= b; reach[S | b] |= b
    return reach[full] != 0
def pc(x): return bin(x).count("1")
def in_class(rows, k, m):
    col = [sum(r >> x & 1 for r in rows) for x in range(m)]; kap = min(col)
    if kap >= k: return None
    t = max(max(1 + pc(r) for r in rows), max(2 + pc(rows[a] ^ rows[b]) for a in range(k) for b in range(a)))
    return kap if t <= kap + 2 else None
def main(seed, k, m, trials):
    rnd = random.Random(seed); found = 0; hyp = 0; cls = 0
    for _ in range(trials):
        p = rnd.choice((0.3, 0.4, 0.5, 0.6, 0.7))
        rows = [sum(1 << x for x in range(m) if rnd.random() < p) for u in range(k)]
        if traceable(rows, k, m): continue
        # push towards edge-maximal non-traceable
        pairs = [(u, x) for u in range(k) for x in range(m) if not rows[u] >> x & 1]; rnd.shuffle(pairs)
        for u, x in pairs:
            rows[u] |= 1 << x
            if traceable(rows, k, m): rows[u] &= ~(1 << x)
        if min(sum(r >> x & 1 for r in rows) for x in range(m)) == 0: continue
        if not all(traceable(rows, k, m, skipx=x) for x in range(m)): continue
        hyp += 1; c = in_class(rows, k, m)
        if c is not None: cls += 1
        ok = any(traceable(rows, k, m, skipx=x, skipy=y) for x in range(m) for y in range(k))
        if not ok:
            found += 1; print("COUNTEREXAMPLE k=%d m=%d class-kappa=%s rows=%s" % (k, m, c, [bin(r)[2:].zfill(m) for r in rows]), flush=True)
    print("seed %d k=%d m=%d: I-hypotraceable non-traceable %d (in class %d); counterexamples %d" % (seed, k, m, hyp, cls, found), flush=True)
if __name__ == "__main__":
    main(*[int(a) for a in sys.argv[1:5]])
