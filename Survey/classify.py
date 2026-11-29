"""What the model leaves out, by cause.

  python Survey/classify.py [log]

Reads export/mod (the declarations of each module), plans/survey/*.plan.skip (what the survey
of Survey/Lean_Survey.thy kept) and optionally the log of the survey (for what was too large or
ran out of time). Only statements and bodies count as references, as in the survey: proofs are
not looked at. A declaration that is left out although everything it refers to is kept is a
cause; every other one is attributed to the causes it reaches.
"""
import re, sys, os, collections

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
tok = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+')
KNOWN_AXIOMS = {'propext', 'funext'}


def parse(line):
    ts = tok.findall(line)
    pos = 0

    def go():
        nonlocal pos
        t = ts[pos]
        pos += 1
        if t == '(':
            xs = []
            while ts[pos] != ')':
                xs.append(go())
            pos += 1
            return xs
        return t
    return go() if ts else None


def name_of(x):
    if isinstance(x, list):          # (u byte ...): a name with other than 7-bit characters
        return bytes(int(b) for b in x[1:]).decode('utf-8')
    return x[1:-1]


def strip(n):
    return n[5:] if n.startswith('Impl.') else n


def internal(n):
    return any(c.startswith('_') or c.startswith('match_') for c in n.split('.'))


mods = [m for m in open(root + '/export/mod/modules.txt').read().split()
        if os.path.exists(root + '/plans/survey/' + m + '.plan.skip')]
decl = {}       # name -> dict(mod, kind, refs, detail)
order = []
kept = set()

for m in mods:
    kept |= set(open(root + '/plans/survey/' + m + '.plan.skip', encoding='utf-8').read().split('\n')) - {''}
    E = {}

    def reach(i):
        seen = set(); cs = set(); st = [i]
        while st:
            j = st.pop()
            if j in seen:
                continue
            seen.add(j)
            ch, c = E[j]
            if c:
                cs.add(c)
            st.extend(ch)
        return cs

    raw = {}    # raw name -> (kind, fields)
    seq = []
    for line in open(root + '/export/mod/' + m + '.sexp', encoding='utf-8'):
        if line.startswith('(E '):
            t = tok.findall(line)
            i = int(t[2]); k = t[3]
            if k == 'const':
                x = parse(line)
                E[i] = ([], strip(name_of(x[3])))
            elif k in ('app', 'lam', 'pi'):
                E[i] = ([int(t[4]), int(t[5])], None)
            elif k == 'let':
                E[i] = ([int(v) for v in t[4:7]], None)
            elif k == 'proj':
                E[i] = ([int(t[-2])], None)
            else:
                E[i] = ([], None)
        elif line.startswith('(L ') or len(line) < 4:
            continue
        else:
            x = parse(line)
            n = name_of(x[1])
            if n not in raw:
                seq.append(n)
            raw[n] = x
    for n in seq:
        x = raw[n]
        k = x[0]
        if n.startswith('Impl.') and strip(n) in raw:
            continue                # stands in for the body of the constant, below
        name = strip(n)
        impl = raw.get('Impl.' + name) if not n.startswith('Impl.') else None
        ty = reach(int(x[3]))
        detail = ''
        if impl is not None and impl[0] in ('def', 'opaque', 'thm'):
            refs = ty | (reach(int(impl[4])) if k != 'thm' else set())
            kind = 'thm' if k == 'thm' else 'def'
        elif k in ('def', 'opaque'):
            refs = ty | reach(int(x[4])); kind = 'def'
        elif k == 'thm':
            refs = ty; kind = 'thm'
        elif k == 'ind':
            nidx, ctors, rec = int(x[5]), x[6], x[7]
            refs = set(ty)
            if nidx == 0 and len(ctors) == 1 and rec == '0':
                kind = 'struct'
                c = raw.get(name_of(ctors[0]))
                if c is not None:
                    refs |= reach(int(c[3]))
            else:
                kind = 'ind'
                detail = ('recursive' if rec != '0' else
                          'indexed' if nidx > 0 else
                          'no constructor' if len(ctors) == 0 else 'several constructors')
                for c in ctors:
                    c = raw.get(name_of(c))
                    if c is not None:
                        refs |= reach(int(c[3]))
        elif k == 'ctor':
            kind = 'ctor'; refs = {strip(name_of(x[4]))}
        elif k == 'rec':
            kind = 'rec'; refs = {name.rsplit('.', 1)[0]}
        elif k == 'axiom':
            kind = 'def' if name in KNOWN_AXIOMS else 'axiom'; refs = ty
        elif k == 'quot':
            kind = 'quot'; refs = set()
        else:
            continue
        refs.discard(name)
        if name not in decl:
            order.append(name)
        decl[name] = dict(mod=m, kind=kind, refs=refs, detail=detail)

# what the base environment declares (Port/CIC_Port.thy)
kept |= {'Nat', 'Nat.zero', 'Nat.succ', 'Nat.rec', 'Eq', 'Eq.refl', 'Eq.rec'}

# the constructor of a structure is kept with it
for n, d in decl.items():
    if d['kind'] == 'ctor' and next(iter(d['refs']), None) in kept:
        kept.add(n)

# what can be referred to from outside: public names, and what they refer to
acc = set()
st = [n for n in decl if not internal(n)]
while st:
    n = st.pop()
    if n in acc or n not in decl:
        continue
    acc.add(n)
    st.extend(decl[n]['refs'])

log = open(sys.argv[1], encoding='utf-8').read() if len(sys.argv) > 1 else ''
timed = set(re.findall(r'no result in [0-9.]+s: (\S+)', log))
large = set()
for l in re.findall(r'too large: (.*)', log):
    large |= set(l.split(', '))

out = [n for n in order if n in acc and n not in kept]
outset = set(out)
causes = {}


def cause_of(n, path=()):
    if n in causes:
        return causes[n]
    bad = [r for r in decl[n]['refs'] if r in outset and r not in path]
    if not bad:
        res = frozenset([n])
    else:
        res = frozenset().union(*[cause_of(r, path + (n,)) for r in bad])
    causes[n] = res
    return res


sys.setrecursionlimit(100000)
for n in out:
    cause_of(n)


def cls(n):
    d = decl[n]
    if n in large:
        return 'over the size limit'
    if n in timed:
        return 'no result in time'
    if d['kind'] == 'ind':
        return 'inductive type: ' + d['detail']
    if d['kind'] in ('axiom', 'quot'):
        return d['kind']
    if d['kind'] in ('ctor', 'rec'):
        return d['kind'] + ' of a kept type'
    return 'rejected: ' + d['kind']


roots = [n for n in out if causes[n] == frozenset([n])]
blocked = collections.defaultdict(set)      # root -> what it blocks
for n in out:
    for r in causes[n]:
        if r != n:
            blocked[r].add(n)

print('modules %d, declarations %d, accessible %d, kept %d, left out %d (causes %d)' % (
    len(mods), len(decl), len(acc), len(acc & kept), len(out), len(roots)))
print()
print('%-40s %7s %9s %9s' % ('class of cause', 'causes', 'blocked', 'only by'))
by = collections.defaultdict(list)
for r in roots:
    by[cls(r)].append(r)
rootcls = {r: cls(r) for r in roots}
rows = []
for c, rs in by.items():
    bl = set().union(*[blocked[r] for r in rs]) if rs else set()
    only = [n for n in bl if all(rootcls[r] == c for r in causes[n])]
    rows.append((len(bl) + len(rs), c, len(rs), len(bl), len(only)))
for _, c, a, b, o in sorted(rows, reverse=True):
    print('%-40s %7d %9d %9d' % (c, a, b, o))
print()
print('largest causes (declarations blocked; of these, blocked by nothing else)')
for r in sorted(roots, key=lambda r: -len(blocked[r]))[:40]:
    only = sum(1 for n in blocked[r] if causes[n] == frozenset([r]))
    print('%5d %5d  %-44s %s  [%s]' % (len(blocked[r]), only, r, rootcls[r], decl[r]['mod']))
print()
print('%-34s %6s %6s %6s' % ('module', 'access', 'kept', 'out'))
for m in mods:
    a = [n for n in acc if decl[n]['mod'] == m]
    print('%-34s %6d %6d %6d' % (m, len(a), sum(1 for n in a if n in kept), sum(1 for n in a if n not in kept)))
print()
for c in sorted(by):
    if c.startswith('rejected') or c.endswith('kept type'):
        print(c + ':', ', '.join(sorted(by[c], key=lambda r: -len(blocked[r]))[:60]))
