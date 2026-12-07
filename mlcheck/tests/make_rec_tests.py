# Writes recs.sexp: two-constructor inductive types with hand-written recursors, correct and wrong.
out = ["(", "(L 0 zero)", "(L 1 succ 0)", '(L 2 param "u")']
n = [0]
def E(s):
    i = n[0]; n[0] += 1; out.append("(E %d %s)" % (i, s)); return i
def block(name, sortlvl, large, swap, kflag):
    S = E("sort %d" % sortlvl)
    out.append('(ind "%s" () %d 0 0 ("%s.f" "%s.t") 0)' % (name, S, name, name))
    I = E('const "%s" ()' % name)
    out.append('(ctor "%s.f" () %d "%s" 0 0)' % (name, I, name))
    out.append('(ctor "%s.t" () %d "%s" 0 0)' % (name, I, name))
    M = E("sort %d" % (2 if large else 0)); MT = E("pi %d %d" % (I, M))
    b0 = E("bvar 0"); F = E('const "%s.f" ()' % name); mf_ty = E("app %d %d" % (b0, F))
    b1 = E("bvar 1"); T = E('const "%s.t" ()' % name); mt_ty = E("app %d %d" % (b1, T))
    b3 = E("bvar 3"); body = E("app %d %d" % (b3, b0))
    p1 = E("pi %d %d" % (I, body)); p2 = E("pi %d %d" % (mt_ty, p1)); p3 = E("pi %d %d" % (mf_ty, p2)); ty = E("pi %d %d" % (MT, p3))
    def rule(sel):
        a = E("lam %d %d" % (mt_ty, sel)); b = E("lam %d %d" % (mf_ty, a)); return E("lam %d %d" % (MT, b))
    rf = rule(b1); rt = rule(b1 if swap else b0)
    out.append('(rec "%s.rec" (%s) %d 0 0 1 2 %d (("%s.f" 0 %d) ("%s.t" 0 %d)))' % (name, '"u"' if large else "", ty, kflag, name, rf, name, rt))
block("good.MyBool", 1, True, False, 0)
block("bad.MyBoolSwapped", 1, True, True, 0)
block("good.MyOr", 0, False, False, 0)
block("bad.MyOrLarge", 0, True, False, 0)
block("bad.MyBoolK", 1, True, False, 1)
out.append(")")
open("recs.sexp", "w").write("\n".join(out) + "\n")
