#!/usr/bin/env python3
"""
Permanent reproducible cube-partition runner and log auditor for k3_cdcl_search.cpp,
closing 11 <= n <= 18 for Conjecture lem:k3-htough (kappa = 3).

Usage:
  python3 run_k3_cubes.py --audit          # Audit all archived logs in k3_closure_logs/
  python3 run_k3_cubes.py --run 14 5 1     # Re-run a single slice (n, K, exact_alpha)
  python3 run_k3_cubes.py --run-small      # Run all fast slices (n=11..13 non-cubed)
"""

import argparse
import concurrent.futures
import itertools
import os
import re
import subprocess
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
CPP_SRC = os.path.join(SCRIPT_DIR, "k3_cdcl_search.cpp")
LOG_DIR = os.path.join(SCRIPT_DIR, "k3_closure_logs")

# Complete exhaustive table for 11 <= n <= 18 (alpha = 4 for n=17,18 closed pure-hand by Theorem D).
# Each entry: (n, K, exact_alpha, cube_vars) where cube_vars lists pairs (vertex_idx, n_bits)
# partitioning the search space tautologically over all 2^(sum n_bits) assignments to E[v][0..n_bits-1].
SLICES = [
    (11, 4, 1, []),
    (11, 5, 0, []),
    (12, 4, 1, []),
    (12, 5, 1, []),
    (12, 6, 0, []),
    (13, 4, 1, [(12, 4)]),
    (13, 5, 1, []),
    (13, 6, 0, []),
    (14, 4, 1, [(13, 4)]),
    (14, 5, 1, [(13, 5)]),
    (14, 6, 0, [(13, 6)]),
    (15, 4, 1, [(13, 4), (14, 4)]),
    (15, 5, 1, [(14, 5)]),
    (15, 6, 0, [(14, 6)]),
    (16, 4, 1, [(14, 4), (15, 4)]),
    (16, 5, 1, [(14, 5), (15, 5)]),
    (16, 6, 0, [(15, 6)]),
    # n=17, 18 alpha=4 closed pure-hand by Theorem D
    (17, 5, 1, [(15, 5), (16, 5)]),
    (17, 6, 0, [(15, 4), (16, 4)]),
    (18, 5, 1, [(16, 5), (17, 5)]),
    (18, 6, 0, [(16, 4), (17, 4)]),
]


def expected_cubes(cube_vars):
    total_bits = sum(nb for _, nb in cube_vars)
    return 1 << total_bits


def generate_cube_strings(cube_vars):
    if not cube_vars:
        return [""]
    per_var = [
        [f"{v}:{''.join(bits)}" for bits in itertools.product("01", repeat=nb)]
        for v, nb in cube_vars
    ]
    return [";".join(combo) for combo in itertools.product(*per_var)]


def log_path(n, K, exact):
    return os.path.join(LOG_DIR, f"res_{n}_{K}_{exact}.log")


def compile_solver(bin_path):
    subprocess.check_call(["clang++", "-O3", "-std=c++17", CPP_SRC, "-o", bin_path])


def run_one_cube(args):
    bin_path, n, K, exact, cube = args
    cmd = [bin_path, str(n), str(K), str(exact), "5", "1"]
    if cube:
        cmd.append(cube)
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"Nonzero exit {proc.returncode} on {cmd}: {proc.stderr}")
    return cube, proc.stdout.strip()


def run_slice(n, K, exact, cube_vars, workers=None):
    os.makedirs(LOG_DIR, exist_ok=True)
    bin_path = f"/tmp/k3_cdcl_runner_{os.getpid()}"
    compile_solver(bin_path)
    try:
        cubes = generate_cube_strings(cube_vars)
        t0 = time.time()
        tasks = [(bin_path, n, K, exact, c) for c in cubes]
        out_lines = []
        unsat = found = 0
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers or os.cpu_count()) as ex:
            for cube, line in ex.map(run_one_cube, tasks):
                if line.startswith("UNSAT "):
                    unsat += 1
                elif line.startswith("FOUND "):
                    found += 1
                else:
                    raise RuntimeError(f"Unexpected output for cube '{cube}': {line}")
                out_lines.append(f"{line}" + (f" cube={cube}" if cube else ""))
        out_file = log_path(n, K, exact)
        with open(out_file, "w") as f:
            f.write("\n".join(out_lines) + "\n")
        dt = time.time() - t0
        print(f"Slice n={n} K={K} exact={exact}: UNSAT={unsat}/{len(cubes)} FOUND={found} wall={dt:.2f}s -> {out_file}")
        assert unsat == len(cubes) and found == 0
    finally:
        if os.path.exists(bin_path):
            os.remove(bin_path)


def audit_logs():
    ok_all = True
    print(f"{'Slice':16s} {'Cubes':>11s} {'FOUND':>6s} {'Iters':>9s} {'Conflicts':>13s} {'CPU(s)':>9s}")
    print("-" * 70)
    for n, K, exact, cube_vars in SLICES:
        exp = expected_cubes(cube_vars)
        fn = log_path(n, K, exact)
        sym = "=" if exact else ">="
        label = f"n={n:2d} a{sym}{K}"
        if not os.path.exists(fn):
            print(f"{label:16s} MISSING ({fn})")
            ok_all = False
            continue
        unsat = found = tot_iters = tot_confl = 0
        tot_cpu = 0.0
        for line in open(fn):
            if line.startswith("UNSAT "):
                unsat += 1
                m = re.search(r"iters=(\d+) confl=(\d+) time=([0-9.]+)s", line)
                if m:
                    tot_iters += int(m.group(1))
                    tot_confl += int(m.group(2))
                    tot_cpu += float(m.group(3))
            elif line.startswith("FOUND "):
                found += 1
        status = f"{unsat}/{exp}"
        if unsat != exp or found != 0:
            ok_all = False
            status += " [MISMATCH]"
        print(f"{label:16s} {status:>11s} {found:6d} {tot_iters:9d} {tot_confl:13d} {tot_cpu:9.1f}")
    if not ok_all:
        sys.exit(1)
    print("\nALL 21 SLICES (11 <= n <= 18) AUDITED: 100% COMPLETE UNSAT, ZERO FOUND!")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--audit", action="store_true")
    p.add_argument("--run-small", action="store_true")
    p.add_argument("--run", nargs=3, type=int, metavar=("N", "K", "EXACT"))
    p.add_argument("--workers", type=int, default=None)
    args = p.parse_args()
    if args.run_small:
        for n, K, exact, cv in SLICES:
            if not cv:
                run_slice(n, K, exact, cv, args.workers)
    elif args.run:
        n, K, exact = args.run
        match = [cv for sn, sK, se, cv in SLICES if (sn, sK, se) == (n, K, exact)]
        if not match:
            sys.exit(f"Unknown slice {(n, K, exact)}")
        run_slice(n, K, exact, match[0], args.workers)
    if args.audit or (not args.run_small and not args.run):
        audit_logs()
