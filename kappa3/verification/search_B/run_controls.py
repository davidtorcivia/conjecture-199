import subprocess, sys, json
jobs=[('petersen_ok',10,4,['--tree','7','--fix','petersen.json','--no-lemmas']),('petersen_tree_reject',10,4,['--tree','5','--fix','petersen.json','--no-lemmas']),('relaxed12_ok',12,5,['--tree','6','--fix','relaxed12.json','--no-lemmas']),('relaxed12_tree_reject',12,5,['--tree','5','--fix','relaxed12.json','--no-lemmas']),('ham_off',6,3,['--fix','k33.json','--no-lemmas','--no-closure','--no-ham']),('ham_on_reject',6,3,['--fix','k33.json','--no-lemmas','--no-closure']),('free_petersen',10,4,['--tree','7','--no-lemmas'])]
for name,n,k,flags in jobs:
    with open(name+'.log','w') as f:subprocess.run([sys.executable,'search.py',str(n),str(k),'--seconds','20','--prefix',name]+flags,stdout=f,stderr=subprocess.STDOUT,timeout=35,check=True)
    r=json.load(open(name+'.result.json'));print(name,r,flush=True)
    if r['result']=='FOUND':
        from controls import invariant
        print('EXACT',invariant(json.load(open(name+'.graph.json'))),flush=True)
