import re, sys, json
SRC = sys.argv[1]
TOK = re.compile(r"[a-zA-Z](?:')?(?:\^\{\*\})?(?:_(?:\{[^{}]*\}|[a-zA-Z0-9]))?(?:\^\{\*\})?")

def read_group(s, i):
    assert s[i] == '{'
    depth = 0; j = i
    while True:
        if s[j] == '{': depth += 1
        elif s[j] == '}':
            depth -= 1
            if depth == 0: return s[i+1:j], j+1
        j += 1

def norm(t):
    return t.replace(' ', '').replace('{', '').replace('}', '')

def pairs_of(math):
    out = []
    for piece in math.split(','):
        piece = piece.strip()
        if not piece: continue
        toks = TOK.findall(piece)
        if ''.join(toks) != piece.replace(' ', '') or len(toks) != 2:
            return None
        out.append((norm(toks[0]), norm(toks[1])))
    return out

text = open(SRC).read()
cfgs = []
for m in re.finditer(r"\\cl(P|Ch|K)\{", text):
    ln = text.count('\n', 0, m.start()) + 1
    if ln < 10 or 110 < ln < 122: continue
    i = m.end() - 1; args = []
    for _ in range(5):
        a, i = read_group(text, i); args.append(norm(a))
    k = text.find('\\clne{', i)
    body, _ = read_group(text, k + 5)
    groups = []
    for grp in body.split(';'):
        mm = re.search(r"\s(as|by|shown|just|for the same)\b", grp)
        head = grp if mm is None else grp[:mm.start()]
        tail = '' if mm is None else grp[mm.start():].strip()
        ps = []
        for mt in re.findall(r"\$([^$]*)\$", head):
            p = pairs_of(mt)
            if p is None: ps.append(('?', mt))
            else: ps.extend(p)
        groups.append((ps, tail))
    cfgs.append(dict(kind=m.group(1), args=args, line=ln, groups=groups))
if '-j' in sys.argv:
    json.dump(cfgs, open(sys.argv[sys.argv.index('-j')+1], 'w'), indent=0)
for n, c in enumerate(cfgs, 1):
    print(f"#{n} L{c['line']} {c['kind']}[{','.join(c['args'])}]")
    for ps, t in c['groups']:
        print('    ', ' '.join(a + '|' + b for a, b in ps), '::', t)
print(len(cfgs))
