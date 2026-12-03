import subprocess,sys,time,json
for n,k in [(16,5)]+[(17,k) for k in range(5,9)]:
    prefix=f'n{n}_a{k}';t=time.monotonic()
    with open(prefix+'.log','a') as f:
        p=subprocess.Popen([sys.executable,'search.py',str(n),str(k),'--seconds','90','--prefix',prefix],stdout=f,stderr=subprocess.STDOUT)
        try:r=p.wait(timeout=120)
        except subprocess.TimeoutExpired:p.kill();p.wait();r='EXTERNAL_TIMEOUT'
    print(json.dumps({'n':n,'alpha':k,'seconds':time.monotonic()-t,'return':r}),flush=True)
