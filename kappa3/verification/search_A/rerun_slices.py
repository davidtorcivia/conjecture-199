#!/usr/bin/env python3
"""Auditor's re-run driver for the author's solver (compiled copy ./k3s).
Generates every cube independently (all 0/1 strings on the listed (vertex, nbits) rows),
runs them with a pool, and writes one line per cube to rerun_logs/res_<n>_<K>_<flag>.log.
Usage: rerun_slices.py WORKERS n:K:flag[:v,b;v,b] ...
"""
import itertools, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "k3s")
LOG = os.path.join(HERE, "rerun_logs")
os.makedirs(LOG, exist_ok=True)

def cubes(spec):
    if not spec:
        return [""]
    per = [[f"{v}:{''.join(b)}" for b in itertools.product("01", repeat=nb)] for v, nb in spec]
    return [";".join(c) for c in itertools.product(*per)]

def run(args):
    n, K, fl, cube = args
    cmd = [BIN, str(n), str(K), str(fl), "5", "1"] + ([cube] if cube else [])
    p = subprocess.run(cmd, capture_output=True, text=True)
    out = p.stdout.strip().splitlines()
    first = out[0] if out else f"NOOUTPUT rc={p.returncode}"
    return cube, first, p.returncode, out

def main():
    workers = int(sys.argv[1])
    for item in sys.argv[2:]:
        parts = item.split(":")
        n, K, fl = map(int, parts[:3])
        spec = []
        if len(parts) > 3 and parts[3]:
            for vb in parts[3].split(";"):
                v, b = vb.split(",")
                spec.append((int(v), int(b)))
        cs = cubes(spec)
        assert len(cs) == 2 ** sum(b for _, b in spec) and len(set(cs)) == len(cs)
        t0 = time.time()
        fn = os.path.join(LOG, f"res_{n}_{K}_{fl}.log")
        cnt = {"UNSAT": 0, "FOUND": 0, "OTHER": 0}
        with open(fn, "w") as f, ThreadPoolExecutor(workers) as ex:
            for cube, first, rc, out in ex.map(run, [(n, K, fl, c) for c in cs]):
                tag = first.split()[0] if first else "OTHER"
                cnt[tag if tag in cnt else "OTHER"] += 1
                f.write(f"{first} rc={rc} cube={cube}\n")
                if tag != "UNSAT":
                    f.write("\n".join(out) + "\n")
                f.flush()
        print(f"slice n={n} K={K} flag={fl} cubes={len(cs)} {cnt} wall={time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
