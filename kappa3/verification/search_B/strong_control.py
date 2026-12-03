import json,subprocess,sys
from controls import decode,canonical,invariant
s=open('../search_A/mut14.g6').read().strip()
a=canonical(decode(s));json.dump(a,open('strong14.json','w'));print(invariant(a),flush=True)
for off in (True,False):
    prefix='strong14_off' if off else 'strong14_on'
    args=[sys.executable,'search.py','14','5','--fix','strong14.json','--prefix',prefix,'--seconds','30']+(['--no-ham'] if off else [])
    with open(prefix+'.log','w') as f:subprocess.run(args,stdout=f,stderr=subprocess.STDOUT,check=True,timeout=40)
    print(json.load(open(prefix+'.result.json')),flush=True)
