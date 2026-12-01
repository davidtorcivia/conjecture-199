# Stage 6 (refined closure, hist4k) with exact certificates (exactcert2), parallel over chunks of the (sub-case, tau) list
# printed by the hist4j line of an exactcert_full2/3 log.
# usage: exactcert_stage6.py kappa <full log> <outdir> <jobs>       (driver)
#        exactcert_stage6.py kappa --chunk <file with a python list> (worker)
import sys, os, ast, subprocess
def worker(kap, subs):
    import exactcert2 as X, hist4k
    hist4k.linprog = X.exact_linprog
    alive = []
    for (k, m, q, t, h, l, tau) in subs:
        idx = hist4k.feasible_hl(kap, k, m, q, t, h, l, 0, tau, 'count')
        a = any(hist4k.feasible_hl(kap, k, m, q, t, h, l, 0, tau, i) for i in idx)
        if a: alive.append((k, m, q, t, h, l, tau))
        print("sub-case %s: %s; cumulative certified %d, LP-feasible %d, failed %d" % ((k, m, q, t, h, l, tau), "ALIVE" if a else "dead", X.STATS['certified'], X.STATS['feasible'], X.STATS['failed']), flush=True)
    print("CHUNK DONE: sub-cases %d; certified %d, LP-feasible %d, failed %d; alive %s" % (len(subs), X.STATS['certified'], X.STATS['feasible'], X.STATS['failed'], alive), flush=True)
if __name__ == "__main__":
    kap = int(sys.argv[1])
    if sys.argv[2] == "--chunk":
        worker(kap, ast.literal_eval(open(sys.argv[3]).read())); sys.exit()
    logf, outdir, jobs = sys.argv[2], sys.argv[3], int(sys.argv[4]); os.makedirs(outdir, exist_ok=True)
    line = [ln for ln in open(logf) if ln.startswith("hist4j")][-1]
    subs = ast.literal_eval(line[line.index('['):].strip())
    print("sub-cases from the hist4j line:", len(subs), flush=True)
    # interleave so that chunks have similar difficulty
    chunks = [subs[i::jobs] for i in range(jobs)]
    procs = []
    for i, ch in enumerate(chunks):
        open(os.path.join(outdir, "chunk%d.txt" % i), "w").write(repr(ch))
        f = open(os.path.join(outdir, "chunk%d.log" % i), "w")
        procs.append(subprocess.Popen([sys.executable, "-u", os.path.abspath(__file__), str(kap), "--chunk", os.path.join(outdir, "chunk%d.txt" % i)], stdout=f, stderr=subprocess.STDOUT, cwd=os.path.dirname(os.path.abspath(__file__))))
    for p in procs: p.wait()
    print("all chunks done", flush=True)
