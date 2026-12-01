# closure.py seedfile outprefix [maxclasses] [modes]: closure of TFN graphs under single moves (default: 2-switches), up to isomorphism.
import sys, subprocess, time
from conv import *
seed=sys.argv[1]; out=sys.argv[2]; maxc=int(sys.argv[3]) if len(sys.argv)>3 else 2000; modes=(sys.argv[4] if len(sys.argv)>4 else "sw").split(",")
lines=[l for l in open(seed) if l.strip()]
seen={}; queue=[]
for l,c in zip(lines,canon([g6(*parse(l)[1:]) for l in lines])):
    if c not in seen: seen[c]=l; queue.append(l)
t0=time.time(); done=0; f=open(out+".txt","w")
for l in queue: f.write(l)
while queue and len(seen)<maxc:
    l=queue.pop(0); done+=1
    for mode in modes:
        p=subprocess.run(["./perturb",mode],input=l,capture_output=True,text=True)
        res=[x+"\n" for x in p.stdout.split("\n") if x.strip()]
        if not res: continue
        for x,c in zip(res,canon([g6(*parse(x)[1:]) for x in res])):
            if c not in seen:
                lab,n,E=parse(x); x2=fmt("%s_%d"%(out.split('/')[-1],len(seen)),n,E)+"\n"
                seen[c]=x2; queue.append(x2); f.write(x2); f.flush()
    if done%20==0: sys.stderr.write("processed %d, classes %d, queue %d, %.0fs\n"%(done,len(seen),len(queue),time.time()-t0)); sys.stderr.flush()
sys.stderr.write("FINAL processed %d, classes %d, queue left %d (%s), %.0fs\n"%(done,len(seen),len(queue),"closure complete" if not queue else "TRUNCATED",time.time()-t0))
