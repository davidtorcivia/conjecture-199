import sys,subprocess,time,json
for n,k in [(15,5),(15,6),(16,4),(16,5),(16,6)]:
    prefix=f'n{n}_a{k}';start=time.monotonic()
    with open(prefix+'.log','a') as f:
        p=subprocess.Popen([sys.executable,'search.py',str(n),str(k),'--seconds','120','--prefix',prefix],stdout=f,stderr=subprocess.STDOUT)
        try:r=p.wait(timeout=150)
        except subprocess.TimeoutExpired:p.kill();p.wait();r='EXTERNAL_TIMEOUT'
    row={'n':n,'alpha':k,'seconds':time.monotonic()-start,'return':r}
    print(json.dumps(row),flush=True)
