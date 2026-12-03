#!/usr/bin/env python3
"""Sequential, time-limited, resumable schedule: at most two CPU processes.
Re-run with a larger --seconds to continue unfinished journals.
"""
import subprocess, sys, json, time, argparse, os
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=90);a=p.parse_args()
slices=[(14,4)]+[(n,k) for n in range(15,19) for k in range(4 if n<17 else 5,n//2+1)]
for n,k in slices:
    prefix=f'n{n}_a{k}';result=prefix+'.result.json'
    if os.path.exists(result) and json.load(open(result))['result']=='UNSAT':continue
    start=time.monotonic()
    with open(prefix+'.log','a') as log:
        proc=subprocess.Popen([sys.executable,'search.py',str(n),str(k),'--seconds',str(a.seconds),'--prefix',prefix],stdout=log,stderr=subprocess.STDOUT)
        try:ret=proc.wait(timeout=a.seconds+30)
        except subprocess.TimeoutExpired:
            proc.terminate()
            try:proc.wait(timeout=3)
            except subprocess.TimeoutExpired:proc.kill();proc.wait()
            ret='EXTERNAL_TIMEOUT'
    with open('schedule.jsonl','a') as f:f.write(json.dumps({'n':n,'alpha':k,'elapsed':time.monotonic()-start,'return':ret})+'\n')
    print(n,k,ret,round(time.monotonic()-start,2),flush=True)
