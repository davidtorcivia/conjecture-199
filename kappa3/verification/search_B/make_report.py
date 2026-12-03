import json,glob,collections,os
body=open('REPORT_BODY.md').read(); rows=[]; tally=collections.Counter()
for n in range(14,19):
    for k in range(4,n//2+1):
        if n==14 and k>4:continue
        if n>=17 and k==4:
            rows.append((n,k,'SKIPPED: permitted hand exclusion','—','—','—'));continue
        prefix=f'n{n}_a{k}';events=[]
        for line in open(prefix+'.log'):
            try:row=json.loads(line)
            except ValueError:continue
            if row.get('event')=='end':events.append(row)
        result=json.load(open(prefix+'.result.json'))
        stats=collections.Counter()
        for line in open(prefix+'.lazy.jsonl'):stats[json.loads(line)[0]]+=1
        tally.update(stats)
        times=' + '.join('%.2f'%e['seconds'] for e in events)
        if len(events)>1:times+=' = %.2f'%sum(e['seconds'] for e in events)
        if n==14:times+=' + unrecorded initial attempt'
        models=str(sum(e['iterations'] for e in events))+(' + unrecorded' if n==14 else '')
        rows.append((n,k,result['result'],times,models,str(sum(stats.values()))))
unfinished=[f'({n},{k})' for n,k,result,*_ in rows if result=='TIMEOUT']
unsat=[f'({n},{k})' for n,k,result,*_ in rows if result=='UNSAT']
summary='## Results of this run\n\n'
summary+='**Verdict on the full finite-search claim: '+('NOT ESTABLISHED by this run; the named unfinished slices remain a computational gap.**' if unfinished else 'all requested computed slices UNSAT, conditional on the permitted structural inputs.**')+'\n\n'
summary+='Completed UNSAT: '+', '.join(unsat)+'.\n\n'
summary+='Unfinished: '+(', '.join(unfinished) if unfinished else 'none')+'.\n\n'
summary+='Times below are wall seconds reported by the search processes, including encoding/loading within each attempt, not CPU seconds. Different slices sometimes shared the machine; retained journals warm-start later attempts. A timeout means the configured attempt expired between models, not an exhaustive search. No FOUND target was returned.\n\n'
summary+='| n | Exact alpha | Outcome | Attempt times, seconds | Models examined in logged attempts | Saved lazy clauses |\n|---|---|---|---|---|---|\n'
summary+='\n'.join('| '+' | '.join(map(str,r))+' |' for r in rows)+'\n\n'
summary+='The two alpha=4 skips at n=17,18 use exactly the hand exclusions allowed in the assignment; they are not solver results and were not independently re-proved here. No other hand barrier was used to skip a requested slice. In particular the n=2alpha cases were actually attempted. The alpha range follows from the supplied Chvátal–Erdős exclusion of alpha≤3 and toughness: deleting V−I leaves alpha isolated vertices, hence alpha≤n−alpha.\n\n'
summary+='Saved lazy-clause counts over all 19 computed slices (including unfinished searches and resumed journals):\n\n'
tally.setdefault('tough',0)
summary+='| Kind | Clauses |\n|---|---:|\n'+'\n'.join(f'| {kind} | {count:,} |' for kind,count in sorted(tally.items()))+'\n\n'
summary+='These counts are certificates of individual necessary constraints, not counts of non-isomorphic target graphs. Journals can contain duplicate clauses. The final `journal_audit.log` verifies every saved clause. `static_audit.log` verifies each completed final CNF equals a preserved static encoder plus exactly its full lazy journal.\n\n'
# Put concrete outcome first, then scope/provenance.
pos=body.index('## Precise scope and verdict')
body=body[:pos]+summary+body[pos:]
open('REPORT.md','w').write(body)
print('Wrote REPORT.md:',len(unsat),'UNSAT;',len(unfinished),'unfinished;',sum(tally.values()),'saved lazy clauses')
