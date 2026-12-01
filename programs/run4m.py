# Last stage (closure partition + layered closure inequality, hist4m) on the profiles left alive by run4k.py.  Floating point.
# usage: run4m.py kappa "k,m,q,t" "[(h,l,tau,...),...]"
#    or: run4m.py kappa --all <run4k log> <output dir> <parallel jobs>
import sys, ast, re, os, subprocess
def one(kap, k, m, q, t, subs):
    import hist4m
    final = []
    for sub in subs:
        h, l, tau = sub[0], sub[1], sub[2]
        for r in range(kap, tau + 1):
            idx = hist4m.feasible_hl(kap, k, m, q, t, h, l, 0, tau, r, 'count')
            for pu in ('A', 'T', 'R', 'E'):
                ok = [i for i in idx if hist4m.feasible_hl(kap, k, m, q, t, h, l, 0, tau, r, i, pu)]
                if ok: final.append((h, l, tau, r, pu, len(ok)))
        print("  kappa=%d k=%d m=%d q=%d t=%d (h,l,tau)=(%d,%d,%d) done; alive so far %s" % (kap, k, m, q, t, h, l, tau, final), flush=True)
    print("kappa=%d k=%d m=%d q=%d t=%d: %s %s" % (kap, k, m, q, t, "ALIVE AT THE END" if final else "dead", final), flush=True)
if __name__ == "__main__":
    kap = int(sys.argv[1])
    if sys.argv[2] == "--all":
        logf, outdir, par = sys.argv[3], sys.argv[4], int(sys.argv[5])
        os.makedirs(outdir, exist_ok=True)
        jobs = []
        for line in open(logf):
            if 'ALIVE' not in line: continue
            k, m, q, t = [int(v) for v in re.findall(r'k=(\d+) m=(\d+) q=(\d+) t=(\d+)', line)[0]]
            subs = line[line.index('['):].strip()
            jobs.append(("%d,%d,%d,%d" % (k, m, q, t), subs))
        running = []
        for prof, subs in jobs:
            while len(running) >= par:
                running = [p for p in running if p.poll() is None]
                if len(running) >= par: running[0].wait()
            out = open(os.path.join(outdir, "m_%s.log" % prof.replace(',', '_')), "w")
            running.append(subprocess.Popen([sys.executable, "-u", os.path.abspath(__file__), str(kap), prof, subs], stdout=out, stderr=subprocess.STDOUT, cwd=os.path.dirname(os.path.abspath(__file__))))
        for p in running: p.wait()
    else:
        k, m, q, t = [int(x) for x in sys.argv[2].split(',')]
        one(kap, k, m, q, t, ast.literal_eval(sys.argv[3]))
