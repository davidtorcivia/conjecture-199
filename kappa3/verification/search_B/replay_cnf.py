import sys,time,json
from pysat.formula import CNF
from pysat.solvers import Solver
p=sys.argv[1]; name=sys.argv[2] if len(sys.argv)>2 else 'cadical195'; t=time.monotonic()
f=CNF(from_file=p+'.cnf');s=Solver(name=name,bootstrap_with=f.clauses,with_proof=True)
r=s.solve();assert r is False
proof=s.get_proof()
with open(p+'.'+name+'.drat','w') as out:out.write('\n'.join(proof)+'\n')
print(json.dumps({'prefix':p,'solver':name,'result':'UNSAT','seconds':time.monotonic()-t,'proof_lines':len(proof),'stats':s.accum_stats()}),flush=True)
