"""Generate the Isabelle sessions of the GRH chain: the modules of the GRH proof cone (export/<dir>,
in the order of export/<dir>/modules.txt), on top of Lean_Init, without proofs, in theories of a
fixed number of modules each, and sessions of a fixed number of theories each (one session must
finish within the session timeout).

    cd <chain directory>   (or LEAN_CHAIN_DIR=<chain directory>)
    python <this repository>/tools/make_chain.py [modules per theory] [theories per session] [subdirectory of export]
                         [file of planned modules] [gc every n modules] [from session]
                         [single sessions from theory] [cuts]

A module listed in the file of planned modules (one name per line, as the log names it:
Mathlib_Data_Nat_Basic) is loaded by its plan, plans/<module>.plan.skip, without a search; the
others are searched, and their plans written. Session k is GRH_Chain_k in the directory part<k>,
on top of session k-1 (the first on Lean_Init).
"""
import sys, os

# the directory of the chain: its configuration (known_slow.txt, known_fail.txt, special.txt) is read
# there, its sessions (part<k>, ROOT) are written there; the export and the records are beside it
here = os.path.abspath(os.environ.get('LEAN_CHAIN_DIR', '.'))
per = int(sys.argv[1]) if len(sys.argv) > 1 else 250
per_session = int(sys.argv[2]) if len(sys.argv) > 2 else 4
sub = sys.argv[3] if len(sys.argv) > 3 else 'mod'
planned_file = sys.argv[4] if len(sys.argv) > 4 else None
# a full garbage collection after every gc_every modules, from session gc_from on (0: none): Poly/ML
# lets the heap grow towards its limit with garbage otherwise
gc_every = int(sys.argv[5]) if len(sys.argv) > 5 else 0
gc_from = int(sys.argv[6]) if len(sys.argv) > 6 else 1
# from this theory on (counted from 1), each theory is a session of its own: a session that fails
# loses only its own theory, and every theory that checks gets a saved heap (0: never)
single_from = int(sys.argv[7]) if len(sys.argv) > 7 else 0
# module numbers (counted from 1, comma-separated) at which a theory starts besides every per-th: to
# split off the modules before one that failed, so that they get a saved heap
cuts = {int(c) - 1 for c in sys.argv[8].split(',') if c} if len(sys.argv) > 8 else set()
# declarations known to be too slow for now (known_slow.txt, one name per line): their timeouts leave
# them out instead of failing the module (lean_known_slow)
ks_file = os.path.join(here, 'known_slow.txt')
known_slow = [l.strip() for l in open(ks_file, encoding='utf-8') if l.strip() and not l.startswith('#')] \
  if os.path.exists(ks_file) else []
# declarations known not to check for now (known_fail.txt, one name per line): a check on the side
# records them as failures without checking them (lean_known_fail)
kf_file = os.path.join(here, 'known_fail.txt')
known_fail = [l.strip() for l in open(kf_file, encoding='utf-8') if l.strip() and not l.startswith('#')] \
  if os.path.exists(kf_file) else []
# LEAN_OPTIMISTIC=1: no search; a module takes what its plan lists (plans/<module>.plan.skip, what an
# earlier search kept), or everything if it has none, and all of it has to check; the
# certifications run as futures, at most LEAN_CERTIFY_FUTURES (default 4) at once. LEAN_FALLBACK=1: a
# module that does not check by its plan is searched instead (lean_fallback_search; its failures
# must be known at its end, so set LEAN_CERTIFY_FUTURES=0 with it)
if os.environ.get('LEAN_OPTIMISTIC') == '1':
    mode = 'lean_search = false, lean_certify_futures = %s,\n  lean_plan_dir = "../../%s"' % \
      (os.environ.get('LEAN_CERTIFY_FUTURES', '4'), os.environ.get('LEAN_PLAN_DIR', 'plans'))
    if os.environ.get('LEAN_FALLBACK') == '1':
        mode += ', lean_fallback_search = true, lean_keep_all = true'
    # LEAN_SIDE=1: without proofs in the chain, the proofs checked on the side, only to record the
    # result (lean_side_proofs); LEAN_FF=1: what a run before certified is not checked again, and
    # what does not check is kept on the word of an oracle and recorded (lean_fast_forward; also
    # a system option: isabelle build -o lean_fast_forward, which covers Lean_Init as well)
    if os.environ.get('LEAN_SIDE') == '1':
        mode += ',\n  lean_side_proofs = true'
    if os.environ.get('LEAN_FF') == '1':
        mode += ', lean_fast_forward = true'
else:
    # LEAN_PLAN_DIR: where the searches write their plans (default plans)
    mode = 'lean_search = true,\n  lean_keep_all = true, lean_plan_dir = "../../%s"' % \
      os.environ.get('LEAN_PLAN_DIR', 'plans')
# LEAN_TIMEOUT_FAILS=0: a declaration without a result in time is left out and logged, and the
# module goes on (for a survey of what does not check)
timeout_fails = 'false' if os.environ.get('LEAN_TIMEOUT_FAILS') == '0' else 'true'
# LEAN_SLOW_SECONDS: the time a declaration of known_slow.txt may take (lean_slow_seconds; the
# default of the loader is 600)
slow_seconds = (' lean_slow_seconds = %d,' % int(os.environ['LEAN_SLOW_SECONDS'])) \
  if os.environ.get('LEAN_SLOW_SECONDS') else ''
# LEAN_PROOFS=1: the theorems are checked with their proofs (otherwise by their statements)
proofs = os.environ.get('LEAN_PROOFS') == '1'
skip = 'false' if proofs else 'true'
proofs_text = 'with proofs' if proofs else 'without proofs'
mod_dir = os.path.join(here, '..', 'export', sub)
plan_dir = os.path.join(here, '..', 'plans')
mods = [l.strip() for l in open(os.path.join(mod_dir, 'modules.txt'), encoding='utf-8') if l.strip()]
planned = set()
if planned_file:
    planned = {l.strip() for l in open(planned_file, encoding='utf-8') if l.strip()}
# LEAN_COALESCE=1: the modules from the start that a run before certified (a record <module>.ok in
# the plan directory of LEAN_PLAN_DIR whose hash is the SHA-1 of the module file now, and no
# failures in <module>.fail) are one theory: with lean_fast_forward they cost little each, and a
# session of its own costs the start and the heap of a session; after them, theories of per
prefix = 0
if os.environ.get('LEAN_COALESCE') == '1':
    import hashlib
    rec_dir = os.path.join(here, '..', os.environ.get('LEAN_PLAN_DIR', 'plans'))
    def certified(m):
        ok = os.path.join(rec_dir, m + '.ok')
        if not os.path.exists(ok):
            return False
        lines = open(ok, encoding='utf-8').read().splitlines()
        if not lines:
            return False
        with open(os.path.join(mod_dir, m + '.sexp'), 'rb') as f:
            if hashlib.sha1(f.read()).hexdigest() != lines[0].strip():
                return False
        fail = os.path.join(rec_dir, m + '.fail')
        if os.path.exists(fail) and len(open(fail, encoding='utf-8').read().splitlines()) > 1:
            return False
        # complete: what the plan of the module lists is all in the record
        recorded = set(l.strip() for l in lines[1:])
        for ext in ('.plan.skip.new', '.plan.skip'):
            plan = os.path.join(rec_dir, m + ext)
            if os.path.exists(plan):
                wanted = set(l.strip() for l in open(plan, encoding='utf-8') if l.strip())
                return wanted <= recorded
        return len(recorded) > 0
    while prefix < len(mods) and certified(mods[prefix]):
        prefix += 1
    print('certified before:', prefix, 'modules')
# LEAN_COALESCE_MAX: at most that many of them in one theory (a session of about 5 minutes with
# lean_fast_forward: run 26 took 454 s for 1567 modules)
coalesce_max = int(os.environ.get('LEAN_COALESCE_MAX', '900'))
n_co = -(-prefix // coalesce_max)
# special modules (special.txt: a module, the timeout of its session in seconds, the time limit of a
# side check of one of its declarations in seconds; '#' starts a comment): a module with a
# declaration that needs longer or more memory than the others is a theory and a session of its
# own, with these as options of the session, and its side checks one at a time. The options are
# the session's, so the sessions after it have the run's again. A module that is certified and in
# the prefix of certified modules is not special any more.
special = {}
sp_file = os.path.join(here, 'special.txt')
if os.path.exists(sp_file):
    for l in open(sp_file, encoding='utf-8'):
        f = l.split('#')[0].split()
        if len(f) >= 3:
            special[f[0]] = (int(f[1]), int(f[2]))
unknown = [m for m in special if m not in mods]
if unknown:
    sys.exit('special.txt: not modules of the chain: ' + ', '.join(unknown))
# with LEAN_FF=1 what a run before certified is not checked again: a special module whose record
# certifies all of it (as for the prefix, with LEAN_COALESCE=1) costs nothing and is not special.
# It is special where its proofs are checked: a run without the records, or before it has one.
ff_skips = (lambda m: certified(m)) if (os.environ.get('LEAN_FF') == '1' and
  os.environ.get('LEAN_COALESCE') == '1') else (lambda m: False)
sp_at = sorted(mods.index(m) for m in special if mods.index(m) >= prefix and not ff_skips(m))
sp_cuts = {c for i in sp_at for c in (i, i + 1)}
starts = sorted(({0, prefix} if prefix else {0}) |
  {prefix * i // n_co for i in range(n_co)} |
  set(range(prefix, len(mods), per)) | {c for c in cuts | sp_cuts if 0 < c < len(mods)})
# LEAN_SESSION_SECONDS with LEAN_TIMES (the logs of a run before, a glob pattern): theories by time
# and not by number, each of about that many seconds as that run took for its modules (the lines
# 'Lean module "<name>"' and 'in all <t>s' of the log), with LEAN_SESSION_OVERHEAD seconds (default
# 20) for the start of a session and its heap; a module that the logs do not have counts as
# LEAN_MODULE_SECONDS (default 0.4). For a run with lean_fast_forward, where the modules cost what
# reading them costs: the numbers above are for runs that check.
target = float(os.environ.get('LEAN_SESSION_SECONDS', '0'))
if target > 0:
    import re, glob
    times = {}
    for p in glob.glob(os.path.expanduser(os.environ.get('LEAN_TIMES', ''))):
        cur = None
        for l in open(p, encoding='utf-8', errors='replace'):
            m = re.match(r'Lean module "([^"]+)"', l)
            if m:
                cur = m.group(1)
                continue
            m = re.search(r'in all ([0-9.]+)s', l)
            if m and cur:
                times[cur] = float(m.group(1))
                cur = None
    overhead = float(os.environ.get('LEAN_SESSION_OVERHEAD', '20'))
    default = float(os.environ.get('LEAN_MODULE_SECONDS', '0.4'))
    print('times of', len(times), 'modules; of the chain:',
      sum(1 for m in mods if m.replace('.', '_') in times))
    fixed = {c for c in cuts | sp_cuts if 0 < c < len(mods)}
    starts = [0]
    acc = overhead
    for i, m in enumerate(mods):
        # at most LEAN_MODULE_CAP seconds (default 2) for a module: one that was checked in the run
        # of the logs and has a record now took longer there than it will
        t = min(times.get(m.replace('.', '_'), default), float(os.environ.get('LEAN_MODULE_CAP', '2')))
        if i > 0 and (i in fixed or acc + t > target):
            starts.append(i)
            acc = overhead
        acc += t
chunks = [mods[a:b] for a, b in zip(starts, starts[1:] + [len(mods)])]
sp_chunks = {k for k, ch in enumerate(chunks) if len(ch) == 1 and ch[0] in special and starts[k] in sp_at}
split = len(chunks) if single_from <= 0 else min(len(chunks), single_from - 1)
sessions = []
group = []
for k in range(len(chunks)):
    if k in sp_chunks or k >= split:
        if group:
            sessions.append(group)
            group = []
        sessions.append([k])
    else:
        group.append(k)
        if len(group) == per_session:
            sessions.append(group)
            group = []
if group:
    sessions.append(group)
# LEAN_DRY=1: the sessions and their sizes only, nothing written
if os.environ.get('LEAN_DRY') == '1':
    for s, ks in enumerate(sessions, 1):
        print('GRH_Chain_%d: theories %d, modules %d to %d (%d)%s' % (s, len(ks), starts[ks[0]] + 1,
          starts[ks[-1]] + len(chunks[ks[-1]]), sum(len(chunks[k]) for k in ks),
          ' special' if ks[0] in sp_chunks else ''))
    sys.exit(0)

n_planned = 0
roots = []
for s, ks in enumerate(sessions, 1):
    sname = 'GRH_Chain_%d' % s
    sdir = os.path.join(here, 'part%d' % s)
    os.makedirs(sdir, exist_ok=True)
    names = []
    for k in ks:
        ch = chunks[k]
        name = 'GRH_Chain_T%02d' % (k + 1)
        if k == 0:
            prev = 'Lean_Init.Lean_Ready5'
        elif k == ks[0]:
            prev = 'GRH_Chain_%d.GRH_Chain_T%02d' % (s - 1, k)
        else:
            prev = 'GRH_Chain_T%02d' % k
        lines = []
        for j, m in enumerate(ch, 1):
            plan = os.path.join(plan_dir, m + '.plan.skip')
            if m.replace('.', '_') in planned and os.path.exists(plan):
                lines.append('lean_plan "../../plans/%s.plan.skip"' % m)
                n_planned += 1
            lines.append('lean_module "../../export/%s/%s.sexp"' % (sub, m))
            if gc_every and s >= gc_from and j % gc_every == 0:
                lines.append('ML \\<open>ML_Heap.full_gc ()\\<close>')
        body = '\n'.join(lines)
        thy = f'''theory {name}
  imports {prev}
begin

text \\<open>Modules {starts[k] + 1} to {starts[k] + len(ch)} of the cone of the GRH proof. A module with a plan
  takes what the plan lists; the others are searched, and all their declarations are kept: without
  proofs, a search would leave out what only the module's proofs refer to, which a later module's
  statements may need.\\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_grh_chain.log", {mode},
  lean_timeout_fails = {timeout_fails}, lean_known_slow = "{','.join(known_slow)}",{slow_seconds}
  lean_known_fail = "{','.join(known_fail)}"]]

{body}

end
'''
        open(os.path.join(sdir, name + '.thy'), 'w', encoding='utf-8', newline='\n').write(thy)
        names.append(name)
    parent = 'Lean_Init' if s == 1 else 'GRH_Chain_%d' % (s - 1)
    if len(ks) == 1 and ks[0] in sp_chunks:
        sp_timeout, sp_decl = special[chunks[ks[0]][0]]
        opts = 'lean_skip_proofs = %s, timeout = %d, lean_side_decl_seconds = %d, lean_side_max = 1' % \
          (skip, sp_timeout, sp_decl)
        sp_text = ' A special module (special.txt): %s.' % chunks[ks[0]][0]
        print('special:', sname, chunks[ks[0]][0], 'timeout', sp_timeout, 'side check', sp_decl)
    else:
        opts = 'lean_skip_proofs = %s, timeout = 7200' % skip
        sp_text = ''
    roots.append(f'''session {sname} in "part{s}" = {parent} +
  description "
    Theories {ks[0] + 1} to {ks[-1] + 1} of the cone of the GRH proof beyond Init (Batteries,
    Mathlib, the project), as written by #port_cone_modules (lean/ConeModules.lean), {proofs_text}.{sp_text}
  "
  options [{opts}]
  theories
{chr(10).join('    ' + n for n in names)}
''')
open(os.path.join(here, 'ROOT'), 'w', encoding='utf-8', newline='\n').write('\n'.join(roots))
print(len(mods), 'modules in', len(chunks), 'theories,', len(sessions), 'sessions;', n_planned, 'by plans')
