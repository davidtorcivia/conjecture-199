# Generates the configuration tables of app_classes.tex from the prose configurations (prose.json)
# plus reason codes.  Reason codes: automatic from the prose reason phrase, manual where the prose gives none.
import json, re, sys
cfgs = json.load(open(sys.argv[1]))
SRC, OUT = sys.argv[2], sys.argv[3]

def tex(n):
    m = re.match(r"^([a-zA-Z])('?)(?:_(.+?))?(\^\*)?$", n)
    assert m, n
    b, pr, sub, st = m.groups()
    s = b + pr
    if sub:
        s += '_' + (sub if len(sub) == 1 else '{' + sub + '}')
    if st:
        s += '^{*}'
    return s

TABLES = [  # (name, first, last)
    ('c5', 1, 11), ('st12', 12, 15), ('st3a', 16, 31), ('st3b', 32, 50),
    ('st4a', 51, 66), ('st4b', 67, 89), ('thm', 90, 95)]
def table_of(k):
    for nm, a, b in TABLES:
        if a <= k <= b:
            return nm

AUTO = [  # (regex on reason text, code)
    (r'I\$ is independent|the set is independent', 'i'),
    (r'\$[CP]\$ is induced', 'c'),
    (r'y\\in R\(C\)', 'r'),
    (r'\\in M_[02]', 'm'),
    (r'just noted', 'g'),
    (r'shown above|just shown', 'e'),
    (r'anticomplete to \$W\$', 'w'),
    (r'\\in J', 'J'),
    (r'type \\textup\{\(d\)\}', 'd'),
    (r'anticomplete to \$D\$', 'a'),
    (r'A\\cap B=\\emptyset', 'b'),
    (r'\$p_2\$ is anticomplete to \$X_u\$', 'U'),
    (r'\$p_1\$ is anticomplete to \$X_v\$', 'V'),
    (r'no edge between', 'X'),
    (r'\$R\$ is anticomplete to \$M\$', 'a'),
    (r'N_[CPI]\(|form of \$T\$|\\notin B|N_I\(z\)\\cap B', 'n'),
    (r'by assumption|by the choice of|by the assumption on', 'h'),
]
# manual codes for pairs whose prose reason is empty (or "for the same reasons as before"); key: config number -> {pair: code}
def P(s):
    a, b = s.split('|'); return frozenset((a, b))
MAN = {
 14: {'u|v': 'h'}, 15: {'v|u': 'h'}, 16: {'u|v': 'h'}, 18: {'w|v': 'h', 'u|v': 'h'},
 19: {'u|v': 'h', 'w|v': 'h'}, 20: {'w|u': 'h', 'v|u': 'h'}, 21: {'u|w': 'h'},
 24: {'x_k|z': 'n', 'x_k|x_1': 'i', 'x_k|u': 'J'}, 25: {'x_k|z': 'n', 'x_k|v': 'J', 'x_k|x_1': 'i'},
 26: {'u|v': 'h', 'z|x_k': 'n'},
 27: {'x_k|p': 'w', 't|p': 'h'}, 28: {'x_k|p': 'w', 't|p': 'h'},
 29: {'x_k|u': 'J', 'x_k|x_2': 'i', 'x_k|p': 'w', 't|p': 'h'},
 30: {'x_k|v': 'J', 'x_k|u': 'J', 'x_k|p': 'w', 'v|u': 'h', 't|p': 'h'},
 31: {'p_d-1|p_d-2': 'g', 'p_d-1|p_d': 'g'},
 32: {'x_4|z': 'n'}, 33: {'x_4|z': 'n', 'x_4|x_i': 'i', 'x_4|u': 'J'},
 34: {'x_4|z': 'n', 'x_4|v': 'J', 'x_4|x_1': 'i'}, 35: {'u|v': 'h', 'z|x_4': 'n'},
 48: {'x_2|x_4': 'i', 'p|q': 'h'}, 49: {'x_2|x_4': 'i', 't|q': 'e'}, 50: {'x_2|x_4': 'i'},
 52: {'u|v': 'h'}, 54: {'w|b_2': 'h'},
 58: {'a_1|a_2': 'i', 'a_1|p_2': 'U', 'a_2|p_2': 'U', 'a_1|p_3': 'X', 'a_2|p_3': 'X', 'p_1|p_3': 'V'},
 59: {'x_1|z': 'h', 'x_1|x_2': 'i', 'u|x_2': 'X', 'z|x_2': 'e'},
 60: {'z|x_2': 'e', 'u|p_2': 'U', 'u|x_2': 'X'},
 61: {'x_1|z': 'h', 'x_1|x_r': 'i', 'u|x_r': 'n', 'z|p_2': 'e'},
 62: {'x_r|x_2': 'i', 'z|p_2': 'e', 'z|x_2': 'e', 'p_1|x_2': 'V'},
 64: {'w|b_2': 'h'}, 65: {'x_r|u': 'n', 'x_r|v': 'n', 'z|v': 'e', 'u|v': 'h'},
 67: {'t|x_1': 'h'}, 68: {'x_3|w': 'e', 't|v': 'h', 'u|v': 'h'},
 69: {'x_3|v': 'J', 'x_3|x_2': 'i', 't|v': 'h', 't|x_2': 'e'},
 74: {"z'|x_2": 'h'}, 75: {'x_k|w': 'e', "z'|u": 'e', 'v|u': 'h'},
 76: {"x_1|z'": 'e', 'x_1|v': 'n', "u|z'": 'e', 'u|v': 'h', 't|v': 'h'},
 77: {'x_4|x_3': 'i'}, 78: {'x_4|u': 'J', 'x_4|x_1': 'i', "z'|u": 'e', "z'|x_1": 'n', 't|x_1': 'h'},
 79: {'w|x_4': 'n'}, 80: {'z|x_1': 'h'}, 81: {'t|v': 'h', 'u|v': 'h'}, 82: {'t|x_2': 'e'},
 84: {'u|v': 'h', 'u|t': 'h', 'v|t': 'h'}, 85: {'u|v': 'h', 'u|t': 'h', 'v|t': 'h', 'y|x_3': 'n'},
 86: {'x_3|y': 'n', 'x_3|v': 'J', 't|v': 'h', 'y|v': 'h'},
 87: {'x_3|y': 'n', 'x_3|u': 'J', 't|u': 'h'},
 88: {'x_3|y': 'n', 'x_3|u': 'J', 't|z^*': 'e', 't|u': 'h', 'y|u': 'h'},
 89: {'x_3|y': 'n', 'x_3|v': 'J', 'x_3|z^*': 'n', 't|v': 'h', 't|z^*': 'e', 'y|z^*': 'h'},
 92: {'a_1|a_2': 'i', 'a_1|a_3': 'i', 'a_2|a_3': 'i'},
 93: {'u|v': 'h', 'r_1|r_2': 'h'}, 94: {'u|v': 'h', "c|r'": 'h'},
}
MANF = {k: {P(p): c for p, c in d.items()} for k, d in MAN.items()}
used_man = set()
TYPE = {'P': r'\mathsf{P}', 'Ch': r'\mathsf{Ch}', 'K': r'\mathsf{K}'}

def edges(kind, a):
    if kind == 'P':
        return [(a[0], a[1]), (a[1], a[2]), (a[2], a[3]), (a[3], a[4])]
    if kind == 'Ch':
        c, x, y, d, e = a
        return [(c, x), (c, y), (c, d), (d, e)]
    return [(a[0], t) for t in a[1:]]

rows = {nm: [] for nm, _, _ in TABLES}
review = []
for k, c in enumerate(cfgs, 1):
    a = c['args']; kind = c['kind']
    if kind == 'P':
        nota = r'%s[%s]' % (TYPE[kind], ','.join(tex(x) for x in a))
    elif kind == 'Ch':
        nota = r'%s[%s;\,%s,%s;\,%s,%s]' % ((TYPE[kind],) + tuple(tex(x) for x in a))
    else:
        nota = r'%s[%s;\,%s,%s,%s,%s]' % ((TYPE[kind],) + tuple(tex(x) for x in a))
    E = ', '.join('$%s%s$' % (tex(x), tex(y)) for x, y in edges(kind, a))
    NE = []
    for ps, reason in c['groups']:
        for x, y in ps:
            key = frozenset((x, y))
            code = None
            if k in MANF and key in MANF[k]:
                code = MANF[k][key]; used_man.add((k, key)); src = 'manual'
            else:
                for rx, cd in AUTO:
                    if re.search(rx, reason):
                        code = cd; src = 'auto'; break
            assert code, (k, x, y, reason)
            NE.append(r'$%s%s$\rc{%s}' % (tex(x), tex(y), code))
            review.append((table_of(k), code, src, reason, k, x + y))
    rows[table_of(k)].append(r'\cfrow{%d}{$%s$}{%s}{%s}' % (k, nota, E, ', '.join(NE)))
unused = [(k, p) for k, d in MANF.items() for p in d if (k, p) not in used_man]
assert not unused, unused

def block(nm):
    r = rows[nm]
    chunks = [r[i:i + 12] for i in range(0, len(r), 12)]
    out = []
    for j, ch in enumerate(chunks):
        out.append(r'\begin{cftab}' + ('' if j == 0 else '[cont]'))
        out.extend(ch)
        out.append(r'\end{cftab}')
    return '\n'.join(out)

src = open(SRC).read()
for nm, _, _ in TABLES:
    tag = '%%%%TABLE:%s%%%%' % nm
    assert src.count(tag) == 1, tag
    src = src.replace(tag, block(nm))
open(OUT, 'w').write(src)
with open('review.txt', 'w') as f:
    for t in sorted(set(review)):
        f.write('%-5s %s %-6s %-45s #%d %s\n' % t)
print('ok')
