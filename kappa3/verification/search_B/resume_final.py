import subprocess,sys,time,json
for n,k,seconds in [(16,5,120)]+[(18,k,45) for k in range(5,10)]:
    prefix=f'n{n}_a{k}';t=time.monotonic()
    if json.load(open(prefix+'.result.json'))['result']=='UNSAT':continue
    with open(prefix+'.log','a') as f:
        p=subprocess.Popen([sys.executable,'search.py',str(n),str(k),'--seconds',str(seconds),'--prefix',prefix],stdout=f,stderr=subprocess.STDOUT)
        try:r=p.wait(timeout=seconds+30)
        except subprocess.TimeoutExpired:p.kill();p.wait();r='EXTERNAL_TIMEOUT'
    print(json.dumps({'n':n,'alpha':k,'seconds':time.monotonic()-t,'return':r}),flush=True)
