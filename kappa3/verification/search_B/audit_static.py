"""Check each final CNF is exactly a retained static encoder plus its journal."""
import glob,json,re
from pysat.formula import CNF
from search_v1 import Encoding as V1
from search_v2 import Encoding as V2
from search_v4 import Encoding as V4
from search import Encoding as V5
for path in sorted(glob.glob('n*_a*.cnf')):
    n,k=map(int,re.search(r'n(\d+)_a(\d+)',path).groups()); cnf=CNF(from_file=path);found=None
    for rev,cls in [(1,V1),(2,V2),(4,V4),(5,V5)]:
        enc=cls(n,k)
        if enc.cl==cnf.clauses[:len(enc.cl)]:
            journal=[json.loads(line)[1] for line in open(path[:-4]+'.lazy.jsonl')]
            assert cnf.clauses==enc.cl+journal
            assert cnf.nv==enc.pool.top
            found=rev;break
    assert found is not None,path
    print(json.dumps({'file':path,'revision':found,'static':len(enc.cl),'lazy':len(journal),'variables':enc.pool.top}),flush=True)
