import re,json,subprocess,sys
from controls import canonical,invariant
text=open('../search_A/mut_16_5_1.out').read();a=[0]*16
for line in text.splitlines():
    m=re.match(r'\s+(\d+):\s*(.*)',line)
    if m:a[int(m[1])]=sum(1<<int(x) for x in m[2].split())
a=canonical(a);json.dump(a,open('strong16.json','w'));print(invariant(a),flush=True)
for off in (True,False):
    prefix='strong16_off' if off else 'strong16_on'
    with open(prefix+'.log','w') as f:subprocess.run([sys.executable,'search.py','16','5','--prefix',prefix,'--fix','strong16.json']+(['--no-ham'] if off else []),stdout=f,stderr=subprocess.STDOUT,check=True,timeout=20)
    print(json.load(open(prefix+'.result.json')),flush=True)
