#!/usr/bin/env python3
"""Mechanical check of the configuration tables of paper/app_classes.tex.

The kappa = 2 proof (Theorem lem:cl-kappa2 of sec_classes.tex) was first written in prose, with 95
assertions \\clP / \\clCh / \\clK, each followed by \\clne{...} listing its six non-adjacent pairs.
The frozen prose version is classes_tables/sec_classes_prose_2026-11-30.tex.  In the consolidated
paper these assertions are rows \\cfrow{k}{configuration}{edges}{non-edges} of tables in app_classes.tex.

This script parses BOTH files independently and checks:
  1. the prose has 95 configurations, and in each the listed non-edges are exactly the six pairs
     that are not edges of the tree (P_5, chair, K_{1,4}) given by the notation;
  2. the appendix has 95 rows, numbered 1..95 in order, each with five distinct vertices;
  3. in each row the edge column is exactly the edge set of the tree given by the notation,
     and the non-edge column lists exactly the six complementary pairs, each once;
  4. row k has the same tree type, the same vertex tuple, the same edges and the same non-edges
     as the k-th prose configuration;
  5. every reason code of a row is explained in the "Codes in (Ca)--(Cb)" paragraph that covers
     the row, or is one of the global codes i, h, e;
  6. no \\clP/\\clCh/\\clK assertion remains in app_classes.tex or sec_classes.tex, every \\cf{k}
     citation refers to an existing row, and every row is cited at least once; the citations in app_classes.tex
     occur in increasing row order and sec_classes.tex cites exactly (C90) and (C95).
  (Placement of a citation in the right case is not checked beyond this ordering.)
It does NOT check that the reasons are true.

Usage: python3 classes_table_check.py [prose.tex] [app_classes.tex] [sec_classes.tex]
"""
import re, sys, os

HERE = os.path.dirname(os.path.abspath(__file__))
PROSE = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'classes_tables', 'sec_classes_prose_2026-11-30.tex')
APP = sys.argv[2] if len(sys.argv) > 2 else './paper/app_classes.tex'
MAIN = sys.argv[3] if len(sys.argv) > 3 else './paper/sec_classes.tex'

TOK = re.compile(r"[a-zA-Z](?:')?(?:\^\{\*\})?(?:_(?:\{[^{}]*\}|[a-zA-Z0-9]))?(?:\^\{\*\})?")
GLOBAL_CODES = {'i', 'h', 'e'}
errors = []


def err(msg):
    errors.append(msg)


def read_group(s, i):
    assert s[i] == '{', s[i:i + 40]
    depth = 0
    j = i
    while True:
        if s[j] == '{':
            depth += 1
        elif s[j] == '}':
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1


def norm(t):
    return t.replace(' ', '').replace('{', '').replace('}', '').replace('\\,', '')


def split_pair(piece):
    piece = piece.strip()
    toks = TOK.findall(piece)
    if ''.join(toks) != piece.replace(' ', '') or len(toks) != 2:
        return None
    return (norm(toks[0]), norm(toks[1]))


def tree_edges(kind, a):
    if kind == 'P':
        E = [(a[0], a[1]), (a[1], a[2]), (a[2], a[3]), (a[3], a[4])]
    elif kind == 'Ch':
        c, x, y, d, e = a
        E = [(c, x), (c, y), (c, d), (d, e)]
    elif kind == 'K':
        E = [(a[0], t) for t in a[1:]]
    else:
        raise ValueError(kind)
    return {frozenset(p) for p in E}


def all_pairs(a):
    return {frozenset((a[i], a[j])) for i in range(5) for j in range(i + 1, 5)}


# ---------------------------------------------------------------- prose
def parse_prose(path):
    text = open(path).read()
    out = []
    for m in re.finditer(r'\\cl(P|Ch|K)\{', text):
        line = text.count('\n', 0, m.start()) + 1
        i = m.end() - 1
        args = []
        for _ in range(5):
            g, i = read_group(text, i)
            args.append(norm(g))
        # skip the macro definitions (#1..) and the notation paragraph (letters a..e as placeholders)
        if any(x.startswith('#') for x in args):
            continue
        k = text.find('\\clne{', i)
        nxt = re.search(r'\\cl(P|Ch|K)\{', text[i:])
        if k < 0 or (nxt and i + nxt.start() < k):
            # a configuration in the notation paragraph (no non-edge list follows)
            continue
        body, _ = read_group(text, k + 5)
        listed = []
        for grp in body.split(';'):
            mm = re.search(r'\s(as|by|shown|just|for the same)\b', grp)
            head = grp if mm is None else grp[:mm.start()]
            for mt in re.findall(r'\$([^$]*)\$', head):
                for piece in mt.split(','):
                    if piece.strip():
                        p = split_pair(piece)
                        if p is None:
                            err(f'prose line {line}: cannot parse pair {piece!r}')
                        else:
                            listed.append(frozenset(p))
        out.append(dict(kind=m.group(1), args=args, line=line, nonedges=listed))
    return out


# ---------------------------------------------------------------- appendix
def parse_app(path):
    text = open(path).read()
    rows = []
    for m in re.finditer(r'\\cfrow\{', text):
        if text[m.start() - 15:m.start()].find('providecommand') >= 0:
            continue
        i = m.end() - 1
        num, i = read_group(text, i)
        if num.startswith('#'):
            continue
        conf, i = read_group(text, i)
        edges, i = read_group(text, i)
        nonedges, i = read_group(text, i)
        line = text.count('\n', 0, m.start()) + 1
        cm = re.fullmatch(r'\s*\$\\mathsf\{(P|Ch|K)\}\[(.*)\]\$\s*', conf)
        if not cm:
            err(f'app line {line}: cannot parse configuration {conf!r}')
            continue
        kind, inner = cm.group(1), cm.group(2).replace('\\,', '')
        names = [norm(x) for x in re.split(r'[;,]', inner)]
        seps = re.findall(r'[;,]', inner)
        want_seps = {'P': [',', ',', ',', ','], 'Ch': [';', ',', ';', ','], 'K': [';', ',', ',', ',']}[kind]
        if seps != want_seps:
            err(f'app row {num}: separators {seps} do not match notation of {kind}')
        E = []
        for mt in re.findall(r'\$([^$]*)\$', edges):
            p = split_pair(mt)
            if p is None:
                err(f'app row {num}: cannot parse edge {mt!r}')
            else:
                E.append(frozenset(p))
        NE = []
        for mt, code in re.findall(r'\$([^$]*)\$\\rc\{([^}]*)\}', nonedges):
            p = split_pair(mt)
            if p is None:
                err(f'app row {num}: cannot parse non-edge {mt!r}')
            else:
                NE.append((frozenset(p), code))
        if len(re.findall(r'\$', nonedges)) != 2 * len(NE):
            err(f'app row {num}: a non-edge without reason code')
        rows.append(dict(num=int(num), kind=kind, args=names, edges=E, nonedges=NE, pos=m.start(), line=line))
    # legends: "Codes in \textup{(Ca)}--\textup{(Cb)}:" followed by \textsf{x}: ... up to the table
    legends = []
    for m in re.finditer(r'Codes in \\textup\{\(C(\d+)\)\}--\\textup\{\(C(\d+)\)\}:(.*?)(?=\\begin\{cftab\}|%%TABLE)', text, re.S):
        codes = set(re.findall(r'\\textsf\{([A-Za-z])\}:', m.group(3)))
        legends.append((int(m.group(1)), int(m.group(2)), codes))
    return text, rows, legends


prose = parse_prose(PROSE)
app_text, rows, legends = parse_app(APP)
main_text = open(MAIN).read()

# 1. prose
if len(prose) != 95:
    err(f'prose: {len(prose)} configurations, expected 95')
for k, c in enumerate(prose, 1):
    if len(set(c['args'])) != 5:
        err(f'prose #{k} (line {c["line"]}): vertices not distinct')
    want = all_pairs(c['args']) - tree_edges(c['kind'], c['args'])
    if len(c['nonedges']) != 6 or set(c['nonedges']) != want:
        err(f'prose #{k} (line {c["line"]}): non-edge list is not the six required pairs')

# 2./3. appendix rows
if len(rows) != 95:
    err(f'appendix: {len(rows)} rows, expected 95')
if [r['num'] for r in rows] != list(range(1, len(rows) + 1)):
    err('appendix: rows not numbered 1..95 in order')
for r in rows:
    a = r['args']
    if len(a) != 5 or len(set(a)) != 5:
        err(f'row {r["num"]}: vertices not five distinct names: {a}')
        continue
    T = tree_edges(r['kind'], a)
    if len(r['edges']) != 4 or set(r['edges']) != T:
        err(f'row {r["num"]}: edge column differs from the edges of the tree')
    ne = [p for p, _ in r['nonedges']]
    if len(ne) != 6 or set(ne) != all_pairs(a) - T:
        err(f'row {r["num"]}: non-edge column is not the six complementary pairs')

# 4. row k == prose k
for k, (c, r) in enumerate(zip(prose, rows), 1):
    if c['kind'] != r['kind'] or c['args'] != r['args']:
        err(f'row {k}: {r["kind"]}{r["args"]} differs from prose {c["kind"]}{c["args"]} (line {c["line"]})')
        continue
    if tree_edges(c['kind'], c['args']) != set(r['edges']):
        err(f'row {k}: edges differ from prose')
    if set(c['nonedges']) != {p for p, _ in r['nonedges']}:
        err(f'row {k}: non-edges differ from prose')

# 5. codes explained
covered = set()
for r in rows:
    leg = [L for L in legends if L[0] <= r['num'] <= L[1]]
    if len(leg) != 1:
        err(f'row {r["num"]}: covered by {len(leg)} legends')
        continue
    covered.add(r['num'])
    for p, code in r['nonedges']:
        if code not in GLOBAL_CODES and code not in leg[0][2]:
            err(f'row {r["num"]}: code {code!r} not explained in legend (C{leg[0][0]})--(C{leg[0][1]})')
    if not ('\\textsf{i}:' in app_text and '\\textsf{h}:' in app_text and '\\textsf{e}:' in app_text):
        err('global codes i, h, e not explained')

# 6. leftovers and citations
for name, t in (('app_classes.tex', app_text), ('sec_classes.tex', main_text)):
    if re.search(r'\\cl(P|Ch|K)\{|\\clne\{', t):
        err(f'{name}: prose configuration macro still present')
cites = [int(x) for t in (app_text, main_text) for x in re.findall(r'\\cf\{(\d+)\}', t)]
for x in cites:
    if not 1 <= x <= len(rows):
        err(f'citation (C{x}) has no row')
app_cites = [int(x) for x in re.findall(r'\\cf\{(\d+)\}', app_text)]
if app_cites != sorted(app_cites):
    err('citations (Ck) in app_classes.tex are not in non-decreasing order')
main_cites = {int(x) for x in re.findall(r'\\cf\{(\d+)\}', main_text)}
if main_cites != {90, 95}:
    err(f'main text cites {sorted(main_cites)}, expected (C90) and (C95)')
uncited = sorted(set(range(1, len(rows) + 1)) - set(cites))
if uncited:
    err(f'rows never cited: {uncited}')

from collections import Counter
print(f'prose configurations: {len(prose)} {dict(Counter(c["kind"] for c in prose))}')
print(f'appendix rows: {len(rows)} {dict(Counter(r["kind"] for r in rows))}; legends: {[(a, b, "".join(sorted(s))) for a, b, s in legends]}')
print(f'citations \\cf: {len(cites)} ({len(set(cites))} distinct rows)')
if errors:
    print('FAILED:')
    for e in errors:
        print('  ' + e)
    sys.exit(1)
print('OK: the 95 rows of app_classes.tex are exactly the 95 prose configurations, in order, with the same'
      ' tree type, vertices, edges and non-edges; every row lists exactly the six non-adjacent pairs, each with an'
      ' explained reason code; every row is cited.')
