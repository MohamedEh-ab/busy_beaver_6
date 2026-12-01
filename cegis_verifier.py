import os; os.makedirs("outputs/traces", exist_ok=True)
#!/usr/bin/env python3
# Stage 3 (v2): CEGIS modular synthesizer + vector-recurrence proof. Run ./rle_engine first, then: python3 cegis_verifier.py (needs z3-solver)
import glob, sys, itertools, math, time
from fractions import Fraction as F
from math import lcm
try:
    import z3; HAVE_Z3 = True
except ImportError:
    HAVE_Z3 = False
MAX_ITERS, TIMEOUT_MS = 5, 2000
def collatz_trace(x0=27, y0=0, n=200):
    """2-register system: x even -> (x/2, y+1); x odd -> (3x+1, y). Stops when x==1 (HALT) or n steps."""
    x, y, tr = x0, y0, [(x0, y0)]
    for _ in range(n):
        if x == 1: break
        x, y = (x // 2, y + 1) if x % 2 == 0 else (3 * x + 1, y)
        tr.append((x, y))
    return tr
def fit_affine(pts):
    """Exact affine fit x' = a*x + b over Fractions from (x,x') pairs; None if inconsistent/underdetermined."""
    xs = sorted(set(p[0] for p in pts))
    if len(xs) < 2: return None
    (x1, y1), (x2, y2) = [next(p for p in pts if p[0] == xx) for xx in xs[:2]]
    a = F(y2 - y1, x2 - x1); b = y1 - a * x1
    return (a, b) if all(a * px + b == py for px, py in pts) else None
def cegis_fit(seq):
    """Smallest m in {2,3} such that every residue class (x mod m) has an exact affine rule."""
    pairs = list(zip(seq, seq[1:]))
    for m in (2, 3):
        rules = {}
        for r in range(m):
            cls = [p for p in pairs if p[0] % m == r]
            ab = fit_affine(cls) if cls else None
            if ab is None: break
            rules[r] = ab
        else:
            return m, rules
    return None
def holds(rules, m, seq):  # counterexample-guided check against the trace itself
    return all(rules[x % m][0] * x + rules[x % m][1] == x2 for x, x2 in zip(seq, seq[1:]))
def T_z3(m, rules, x, x2):
    cl = []
    for r, (a, b) in rules.items():
        d = lcm(a.denominator, b.denominator)
        cl.append(z3.And(x % m == r, d * x2 == int(a * d) * x + int(b * d)))
    return z3.Or(*cl)
def inductive_check(m, rules, x0, halt=1):
    """Candidate Inv(x)= x>=2 & x not in excl (HALT={x==1}). Unbounded z3.Int, no domain bounds."""
    excl, log = [], []
    for it in range(MAX_ITERS):
        inv = lambda v: z3.And(v >= 2, *[v != c for c in excl])
        x, x2 = z3.Ints('x x2'); s = z3.Solver(); s.set("timeout", TIMEOUT_MS)
        s.add(inv(x), T_z3(m, rules, x, x2), z3.Not(inv(x2)))
        r = s.check(); log.append(str(r))
        if r == z3.unsat:
            s2 = z3.Solver(); s2.set("timeout", TIMEOUT_MS); s2.add(inv(x), x == halt)
            s0 = z3.Solver(); s0.set("timeout", TIMEOUT_MS); s0.add(z3.Not(inv(x0)))
            ok = s2.check() == z3.unsat and s0.check() == z3.unsat
            return ("INDUCTIVE+DISJOINT_FROM_HALT" if ok else "INDUCTIVE_BUT_INIT/HALT_CHECK_FAILED"), log, excl
        if r == z3.unknown: return "UNKNOWN(z3 timeout)", log, excl
        excl.append(s.model()[x].as_long())            # CTI -> refine invariant by excluding it
    return f"NOT_PROVEN(CEGIS exhausted {MAX_ITERS} refinements; CTIs={excl})", log, excl
def probe_cti(m, rules, excl, lim=5000):
    """NOT Z3. Bounded brute force: can only EXHIBIT genuine counterexamples, never prove inductiveness."""
    for x in range(2, lim):
        if x in excl: continue
        a, b = rules[x % m]; x2 = a * x + b
        if x2 < 2 or x2 in excl: return x
    return None
def stage3(name, xs):
    fit = cegis_fit(xs)
    if not fit: return f"{name:<22}| fit: NONE in m{{2,3}} (no exact modular-affine rules)  | Z3: n/a"
    m, rules = fit
    fs = "; ".join(f"x%{m}=={r}: x'={a}*x+{b}" for r, (a, b) in rules.items())
    if HAVE_Z3: zs, _, _ = inductive_check(m, rules, xs[0])
    else:
        excl, ctis = [], []
        for _ in range(MAX_ITERS):
            c = probe_cti(m, rules, excl)
            if c is None: break
            ctis.append(c); excl.append(c)
        zs = f"Z3_UNAVAILABLE (z3 not installed, no network). Bounded probe CTIs={ctis} (valid witnesses; NOT a proof either way)"
    return f"{name:<22}| m={m}, trace-consistent={holds(rules, m, xs)} | {fs} | Z3: {zs}"
def parse_rle_trace(path):
    ev, table = [], ""
    for l in open(path):
        if l.startswith('#'): table = l.split('machine=')[-1].strip(); continue
        if not l.strip(): continue
        i, side, q, hs, lb, rb = l.strip().split('|')
        blk = lambda t: [] if t == '-' else [tuple(map(int, b.split(':'))) for b in t.split(',') if ':' in b]
        ev.append(dict(idx=int(i), side=side, q=q, L=blk(lb), R=blk(rb), trunc='...' in lb + rb))
    return ev, table
vec = lambda e: [n for _, n in e['L']] + [n for _, n in e['R']]
sig = lambda e: (e['q'], tuple(s for s, _ in e['L']), tuple(s for s, _ in e['R']))
def find_period(ev):
    """Smallest p (then earliest start i0) with sig(ev[i]) == sig(ev[i+p]) for all i>=i0, with >=3 cycles observed."""
    for p in range(1, 9):
        for i0 in range(len(ev) - 3 * p):
            if all(sig(ev[i]) == sig(ev[i + p]) for i in range(i0, len(ev) - p)): return p, i0
    return None
def solve(rows, ys):
    """Exact Gauss-Jordan over Fractions: coefficients c with rows.c == ys; (None,'INCONSISTENT') or (c, EXACT|UNDERDETERMINED)."""
    m = [[F(v) for v in r] + [F(y)] for r, y in zip(rows, ys)]; nc, piv, r = len(rows[0]), [], 0
    for c in range(nc):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None: continue
        m[r], m[p] = m[p], m[r]; m[r] = [v / m[r][c] for v in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0: f = m[i][c]; m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        piv.append(c); r += 1
    if any(all(v == 0 for v in row[:-1]) and row[-1] != 0 for row in m): return None, "INCONSISTENT"
    sol = [F(0)] * nc
    for i, c in enumerate(piv): sol[c] = m[i][-1]
    return sol, ("EXACT" if len(piv) == nc else "UNDERDETERMINED")
def fit_cycle_map(pairs):
    k = len(pairs[0][0]); rows = [x + [1] for x, _ in pairs]; A, b, st = [], [], "EXACT"
    for j in range(k):
        c, s = solve(rows, [y[j] for _, y in pairs])
        if c is None: return None, None, "INCONSISTENT"
        A.append(c[:k]); b.append(c[k]); st = s if s != "EXACT" else st
    return A, b, st
def fmt_rec(A, b):
    return [f"x{j+1}' = " + " + ".join(f"{A[j][i]}*x{i+1}" for i in range(len(A)) if A[j][i] != 0) + f" + {b[j]}" for j in range(len(A))]
def prove_cycle_z3(A, b, x0):
    """VC1 base: Inv(x0). VC2 step: Inv(x) & x'=Ax+b => Inv(x'). Inv = all x_i>=1 (no block underflow). Unbounded z3.Int."""
    k = len(x0); xs, xp = z3.Ints(' '.join(f"x{i}" for i in range(k))), z3.Ints(' '.join(f"p{i}" for i in range(k)))
    inv = lambda v: z3.And(*[vi >= 1 for vi in v])
    T = []
    for j in range(k):
        d = lcm(*[A[j][i].denominator for i in range(k)], b[j].denominator)
        T.append(d * xp[j] == sum(int(A[j][i] * d) * xs[i] for i in range(k)) + int(b[j] * d))
    s0 = z3.Solver(); s0.set("timeout", TIMEOUT_MS); s0.add(z3.Not(inv([z3.IntVal(v) for v in x0])))
    s1 = z3.Solver(); s1.set("timeout", TIMEOUT_MS); s1.add(inv(xs), *T, z3.Not(inv(xp)))
    r0, r1 = s0.check(), s1.check()
    if r0 == z3.sat: return "COUNTEREXAMPLE(base case fails)"
    if r1 == z3.sat: return f"COUNTEREXAMPLE(step fails at {s1.model()})"
    if r0 == z3.unsat and r1 == z3.unsat: return "NONHALT_PROVEN_INDUCTIVE"
    return "UNKNOWN(z3 timeout)"
def prove_cycle_fallback(A, b, x0):
    """NOT Z3. Exact decision of the same two VCs: min of a.x+b over {x>=1} is -inf if some a_i<0, else sum(a)+b (attained at x=1)."""
    if any(v < 1 for v in x0): return "COUNTEREXAMPLE(base case fails)"
    for j in range(len(A)):
        if any(a < 0 for a in A[j]) or sum(A[j]) + b[j] < 1: return f"COUNTEREXAMPLE(step fails for x{j+1}')"
    return "NONHALT_PROVEN_INDUCTIVE"
def stage3_vector(path):
    ev, table = parse_rle_trace(path)
    print(f"[{path}] machine={table} right-side sections={len(ev)} HALT transitions in table: {'Z' in table}")
    if any(e['trunc'] for e in ev) or len(ev) < 8: return print("  trace truncated/too short: NO PROOF ATTEMPTED")
    per = find_period(ev)
    if not per: return print("  no periodic block-structure in trace: NO PROOF ATTEMPTED (UNKNOWN)")
    p, i0 = per; pairs = [(vec(ev[i]), vec(ev[i + p])) for i in range(i0, len(ev) - p)]; k = len(pairs[0][0])
    const = {j: pairs[0][0][j] for j in range(k) if len({pr[0][j] for pr in pairs} | {pr[1][j] for pr in pairs}) == 1}   # blocks that never change length
    keep = [j for j in range(k) if j not in const]
    print(f"  Poincare return = {p} consecutive section(s), steady from event {ev[i0]['idx']}; states {[ev[i0+i]['q'] for i in range(p)]}; "
          f"x(t0)={vec(ev[i0])}; samples={len(pairs)}; constant blocks={ {f'x{j+1}': c for j, c in const.items()} }")
    if not keep: return print("  all blocks constant: exact recurrence (config repeats)") or True
    rp = [([x[j] for j in keep], [y[j] for j in keep]) for x, y in pairs]; A, b, st = fit_cycle_map(rp)
    print(f"  fit over variable blocks {[f'x{j+1}' for j in keep]}: {st}")
    if A is None: return print("  vector fit INCONSISTENT -> COUNTEREXAMPLE to affine hypothesis")
    for r_, j in enumerate(keep): print(f"  x{j+1}' = " + " + ".join(f"{A[r_][c]}*x{keep[c]+1}" for c in range(len(keep)) if A[r_][c] != 0) + f" + {b[r_]}")
    print("  guard/invariant: x_i >= 1 for all block lengths (no block underflows to a different transition)")
    if st != "EXACT": return print("  PROOF WITHHELD: fit is underdetermined (not enough distinct samples) -> no verdict") or True
    x0 = [vec(ev[i0])[j] for j in keep]
    if HAVE_Z3: print("  Z3 verdict:", prove_cycle_z3(A, b, x0))
    else: print("  Z3 verdict: Z3_UNAVAILABLE (z3 not installed). Exact LP-corner fallback (NOT Z3, same VCs):", prove_cycle_fallback(A, b, x0))
    print("  soundness scope: proof is about the FITTED cycle map; it is validated only by the traced cycles (+ C++ fold ground-truth), NOT derived symbolically from the machine table.")
    return True

# ======================= v3: symbolic block-level executor over the RAW transition table (pure Python, exact) =======================
# Symbolic block-level executor over the RAW transition table (pure Python, exact; no z3 needed for derivation)
import itertools, math, time
class Unsupported(Exception): pass
class NeedSplit(Exception):
    def __init__(s, e, t): s.e, s.t = e, t
class P:                                   # tiny exact polynomial over Fractions: {((var,pow),..): coef}
    def __init__(s, d=None): s.d = {k: F(v) for k, v in (d or {}).items() if v != 0}
    @staticmethod
    def co(x): return x if isinstance(x, P) else P({(): x})
    @staticmethod
    def v(n): return P({((n, 1),): 1})
    def __add__(a, b):
        d = dict(a.d)
        for k, v in P.co(b).d.items(): d[k] = d.get(k, 0) + v
        return P(d)
    __radd__ = __add__
    def __neg__(a): return P({k: -v for k, v in a.d.items()})
    def __sub__(a, b): return a + (-P.co(b))
    def __rsub__(a, b): return P.co(b) - a
    def __mul__(a, b):
        d = {}
        for k1, v1 in a.d.items():
            for k2, v2 in P.co(b).d.items():
                m = dict(k1)
                for n, p in k2: m[n] = m.get(n, 0) + p
                k = tuple(sorted(m.items())); d[k] = d.get(k, 0) + v1 * v2
        return P(d)
    __rmul__ = __mul__
    def __eq__(a, b): return a.d == P.co(b).d
    def __hash__(a): return hash(frozenset(a.d.items()))
    def vars(a): return {n for k in a.d for n, _ in k}
    def const(a): return a.d.get((), F(0))
    def is_const(a): return not a.vars()
    def lin(a):
        co = {}
        for k, v in a.d.items():
            if k == (): continue
            if len(k) != 1 or k[0][1] != 1: raise Unsupported("nonlinear count")
            co[k[0][0]] = v
        return co, a.const()
    def subs(a, m):
        r = P()
        for k, v in a.d.items():
            t = P.co(v)
            for n, p in k:
                for _ in range(p): t = t * m.get(n, P.v(n))
            r = r + t
        return r
    def __repr__(a):
        if not a.d: return "0"
        ts = []
        for k, v in sorted(a.d.items(), key=lambda kv: (-sum(p for _, p in kv[0]), kv[0])):
            mono = "*".join(n if p == 1 else f"{n}^{p}" for n, p in k)
            ts.append(f"{v}" if not mono else (mono if v == 1 else f"{v}*{mono}"))
        return " + ".join(ts).replace("+ -", "- ")
class St:
    def __init__(s): s.q = 0; s.L = []; s.R = []; s.raw = P(); s.dom = {}; s.orig = {}; s.hist = []; s.outs = []; s.steps = 0; s.dirty = False
    def copy(s):
        n = St(); n.q = s.q; n.L = list(s.L); n.R = list(s.R); n.raw = s.raw; n.dom = dict(s.dom)
        n.orig = dict(s.orig); n.hist = list(s.hist); n.outs = list(s.outs); n.steps = s.steps; n.dirty = s.dirty; return n
snap = lambda st: (st.q, tuple(st.L), tuple(st.R), st.raw)
key = lambda h: (h[0], tuple(s for s, _ in h[1]), tuple(s for s, _ in h[2]))
counts = lambda h: [n for _, n in h[1]] + [n for _, n in h[2]]
def decide(dom, e, t):                      # exact for linear exprs with nonneg coefs over {v >= lb}; None = undecided
    co, c = e.lin()
    if any(v < 0 for v in co.values()): raise Unsupported("negative coefficient in count")
    lb = c + sum(v * dom[k] for k, v in co.items())
    if lb >= t: return True
    return False if not co else None
class Ctx:
    def __init__(s, dom=None, script=None, secq=None): s.dom, s.script, s.secq, s.rec, s.rcons = dom, script, secq, [], []
    def ge2(s, e):
        if s.script is None:
            r = decide(s.dom, e, 2)
            if r is None: raise NeedSplit(e, 2)
            if not r and not (e.is_const() and e.const() == 1): raise Unsupported("empty/invalid block")
            s.rec.append(r); return r
        r = s.script.pop(0); s.rcons.append(('g', e, 2, r)); return r
def pop1(stk, ctx):
    if not stk: return 0
    s, e = stk[-1]
    if ctx.ge2(e): stk[-1] = (s, e - 1)
    else: stk.pop()
    return s
def push(stk, s, n):
    if not stk and s == 0: return
    if stk and stk[-1][0] == s: stk[-1] = (s, stk[-1][1] + n)
    else: stk.append((s, n))
def step(st, tab, ctx):                     # one lifted macro-step; mirrors rle_engine.cpp Stage 1 exactly
    L, R = st.L, st.R; s = R[-1][0] if R else 0; t = tab[st.q][s]
    if t is None: return 'HALT'
    w, d, nx = t
    if nx == st.q:
        if d == 1:
            if not R: return 'BLANK_SWEEP'
            _, n = R.pop(); push(L, w, n); st.raw = st.raw + n
        else:
            if not L and s == 0: return 'BLANK_SWEEP'
            n = P.co(1); pop1(R, ctx)
            if L and L[-1][0] == s: n = n + L[-1][1]; L.pop()
            push(R, w, n); c = pop1(L, ctx); push(R, c, P.co(1)); st.raw = st.raw + n
    else:
        st.raw = st.raw + 1; pop1(R, ctx)
        if d == 1: push(L, w, P.co(1))
        else: push(R, w, P.co(1)); c = pop1(L, ctx); push(R, c, P.co(1))
        st.q = nx
    if d == 1 and not R and st.q == ctx.secq: return 'SEC'
    return None
def subst(st, m):
    n = st.copy(); f = lambda e: e.subs(m)
    n.L = [(s, f(c)) for s, c in n.L]; n.R = [(s, f(c)) for s, c in n.R]; n.raw = f(n.raw)
    n.orig = {k: f(v) for k, v in n.orig.items()}
    n.hist = [(h[0], tuple((s, f(c)) for s, c in h[1]), tuple((s, f(c)) for s, c in h[2]), f(h[3])) for h in n.hist]
    for v in m: n.dom.pop(v, None)
    return n
_fresh = itertools.count()
def split_ge(st, e, t):                     # undecided (e >= t): branch true (raise lb) / false (enumerate finite values)
    co, c = e.lin()
    if len(co) != 1: raise Unsupported("multi-variable guard")
    (v, a), = co.items(); w = math.ceil((t - c) / a); lb = st.dom[v]
    ch = st.copy(); ch.dom[v] = max(lb, w); out = [ch]
    for val in range(lb, w): out.append(subst(st, {v: P.co(val)}))
    return out
def split_mod(st, v, m):                    # v = m*u + r, r in [0,m)
    out = []
    for r in range(m):
        u = f"{v.split('_')[0]}_{next(_fresh)}"; ch = subst(st, {v: P.v(u) * m + r})
        ch.dom[u] = max(0, -((-(st.dom[v] - r)) // m)); out.append(ch)
    return out
def normalize(st):                          # drop blocks whose count became exactly 0, merge neighbours
    for stk in (st.L, st.R):
        i = 0
        while i < len(stk):
            r = decide(st.dom, stk[i][1], 1)
            if r is None: raise NeedSplit(stk[i][1], 1)
            if not r:
                if not (stk[i][1].is_const() and stk[i][1].const() == 0): raise Unsupported("negative block")
                stk.pop(i); continue
            i += 1
        j = 1
        while j < len(stk):
            if stk[j][0] == stk[j - 1][0]: stk[j - 1] = (stk[j][0], stk[j - 1][1] + stk[j][1]); stk.pop(j)
            else: j += 1
SKIPPED = []                                  # families dropped because a variable ALT block sits above another block (parity class not modelled)
ALT = False                                   # set by pipeline(): trace contains period-2 (ALT) tokens -> use the ALT-aware executor
class NeedPar(Exception):
    def __init__(s, e): s.e = e
class CtxA:                                 # decision context for the ALT-aware executor: count thresholds ge(e,t) and parity par(e)
    def __init__(s, dom=None, script=None, secq=None): s.dom, s.script, s.secq, s.rec, s.rcons = dom, script, secq, [], []
    def ge(s, e, t):
        if s.script is None:
            r = decide(s.dom, e, t)
            if r is None: raise NeedSplit(e, t)
            if not r and not (e.is_const() and e.const() >= 1): raise Unsupported("empty/invalid block")
            s.rec.append(r); return r
        r = s.script.pop(0); s.rcons.append(('g', e, t, r)); return r
    def par(s, e):
        if s.script is None:
            co, c = e.lin()
            if any(a % 2 != 0 for a in co.values()): raise NeedPar(e)
            r = int(c) % 2; s.rec.append(r); return r
        r = s.script.pop(0); s.rcons.append(('p', e, None, r)); return r
# ---- ALT-aware stack operations: exact Python mirror of the C++ St (codes 0/1 = RUN n>=2; 2/3 = ALT of m>=1 alternating cells, nearest cell = code-2)
def a_near(stk): return 0 if not stk else (stk[-1][0] if stk[-1][0] < 2 else stk[-1][0] - 2)
def a_push1(stk, c, ctx, disc=True):
    if not stk:
        if c == 0 and disc: return
        stk.append((2 + c, P.co(1))); return
    s_, n = stk[-1]
    if s_ < 2:
        if c == s_: stk[-1] = (s_, n + 1)
        else: stk.append((2 + c, P.co(1)))
    else:
        a = s_ - 2
        if c != a: stk[-1] = (2 + c, n + 1)
        else:
            stk.pop()
            if ctx.ge(n, 2): stk.append((2 + (1 - a), n - 1))
            stk.append((a, P.co(2)))
def a_pop1(stk, ctx):
    if not stk: return 0
    s_, n = stk[-1]; c = s_ if s_ < 2 else s_ - 2
    if s_ < 2:
        if ctx.ge(n, 3): stk[-1] = (s_, n - 1)
        else: stk.pop(); a_push1(stk, s_, ctx, False)         # RUN of 2 leaves one unit cell (merges into a neighbouring ALT)
    elif not ctx.ge(n, 2): stk.pop()
    else: stk[-1] = (5 - s_, n - 1)                            # peel the nearest cell: ALT phase flips (01)^k <-> (10)^k, k -> k-1
    return c
def a_popRun(stk, ctx):
    if stk[-1][0] < 2: stk.pop()
    else: a_pop1(stk, ctx)
def a_pushRun(stk, c, n, ctx, disc=True):
    if not ctx.ge(n, 2): a_push1(stk, c, ctx, disc); return
    if not stk:
        if c == 0 and disc: return
        stk.append((c, n)); return
    s_, t = stk[-1]
    if s_ < 2:
        if s_ == c: stk[-1] = (c, t + n)
        else: stk.append((c, n))
    else:
        a = s_ - 2
        if c == a:
            stk.pop()
            if ctx.ge(t, 2): stk.append((2 + (1 - a), t - 1))
            stk.append((c, n + 1))
        else: stk.append((c, n))
def a_pushAlt(stk, w1, w2, n, ctx, disc=True):               # push n cells in order w1,w2,w1,...; the last written cell is nearest
    if w1 == w2: a_pushRun(stk, w1, n, ctx, disc); return
    if not ctx.ge(n, 2): a_push1(stk, w1, ctx, disc); return
    last = w1 if ctx.par(n) else w2; e = w1
    if not stk:
        if e == 0 and disc:
            n = n - 1
            if not ctx.ge(n, 2): stk.append((2 + last, n)); return
        stk.append((2 + last, n)); return
    s_, t = stk[-1]
    if s_ < 2:
        if e == s_: stk[-1] = (s_, t + 1); stk.append((2 + last, n - 1))
        else: stk.append((2 + last, n))
    else:
        b = s_ - 2
        if e != b: stk[-1] = (2 + last, n + t)                 # merge adjacent ALT blocks
        else:
            stk.pop()
            if ctx.ge(t, 2): stk.append((2 + (1 - b), t - 1))
            stk.append((e, P.co(2))); stk.append((2 + last, n - 1))
def step_a(st, tab, ctx):                                     # mirror of rle_engine.cpp macro_step (incl. 2-cycle lifting over a whole ALT block)
    L, R = st.L, st.R; s_ = a_near(R); t = tab[st.q][s_]
    if t is None: return 'HALT'
    w, d, nx = t
    def two(a):
        if nx < 0: return None
        t2 = tab[nx][1 - a]
        return t2 if (t2 and t2[1] == d and t2[2] == st.q) else None
    def sec(): return 'SEC' if (d == 1 and not R and st.q == ctx.secq) else None
    if d == 1:
        if R and R[-1][0] >= 2:
            t2 = two(s_)
            if t2:
                m = R[-1][1]; R.pop(); a_pushAlt(L, w, t2[0], m, ctx); st.raw = st.raw + m
                if ctx.par(m): st.q = nx
                return sec()
        if nx == st.q:
            if not R: return 'BLANK_SWEEP'
            n = R[-1][1] if R[-1][0] < 2 else P.co(1)
            a_popRun(R, ctx); a_pushRun(L, w, n, ctx); st.raw = st.raw + n; return sec()
        st.raw = st.raw + 1; a_pop1(R, ctx); a_push1(L, w, ctx); st.q = nx; return sec()
    if L and L[-1][0] >= 2 and a_near(L) == 1 - s_:
        t2 = two(s_)
        if t2:
            n = L[-1][1] + 1; a_pop1(R, ctx); L.pop(); a_pushAlt(R, w, t2[0], n, ctx); st.raw = st.raw + n
            if ctx.par(n): st.q = nx
            a_push1(R, a_pop1(L, ctx), ctx); return None
    if nx == st.q:
        if not L and s_ == 0: return 'BLANK_SWEEP'
        n = P.co(1); a_pop1(R, ctx)
        if L and a_near(L) == s_:
            n = n + (L[-1][1] if L[-1][0] < 2 else 1); a_popRun(L, ctx)
        a_pushRun(R, w, n, ctx); a_push1(R, a_pop1(L, ctx), ctx); st.raw = st.raw + n; return None
    st.raw = st.raw + 1; a_pop1(R, ctx); a_push1(R, w, ctx); a_push1(R, a_pop1(L, ctx), ctx); st.q = nx; return None
def a_canon(blocks, dom):                                    # re-canonicalize (bottom->top) by re-pushing: drops empty blocks, merges, fixes RUN n=1
    ctx = CtxA(dom=dom); out = []
    for code, n in blocks:
        r = decide(dom, n, 1)
        if r is None: raise NeedSplit(n, 1)
        if not r:
            if n.is_const() and n.const() == 0: continue
            raise Unsupported("negative block")
        if code < 2: a_pushRun(out, code, n, ctx, False)
        elif not out: out.append((code, n))
        else:
            a = code - 2; e = a if ctx.par(n) else 1 - a; a_pushAlt(out, e, 1 - e, n, ctx, False)
    return out
def accelerate(st, tab, secq, alt=False):
    n = len(st.hist) - 1; kn = key(st.hist[n])
    i = next((j for j in range(n - 1, -1, -1) if key(st.hist[j]) == kn), None)
    if i is None: return None
    c0, c1 = counts(st.hist[i]), counts(st.hist[n]); dl = [b - a for a, b in zip(c0, c1)]
    if not all(d.is_const() for d in dl): return None
    dl = [d.const() for d in dl]
    if all(d == 0 for d in dl): return ('CYCLE',)
    zs = [P.v(f"z{k}") for k in range(len(dl))]; h0 = st.hist[i]; nl = len(h0[1]); g = St(); g.q = h0[0]
    g.L = [(s, zs[k]) for k, (s, _) in enumerate(h0[1])]; g.R = [(s, zs[nl + k]) for k, (s, _) in enumerate(h0[2])]
    ctx = (CtxA if alt else Ctx)(script=[o for outs in st.outs[i:n] for o in outs], secq=None); sf = step_a if alt else step
    for _ in range(n - i):
        if sf(g, tab, ctx): return None
    gh = snap(g)
    if key(gh) != kn or any(not (b - z == d) for b, z, d in zip(counts(gh), zs, dl)): return None
    codes = [s for s, _ in h0[1]] + [s for s, _ in h0[2]]
    cands = []
    for kind, e, t, o in ctx.rcons:
        co, _ = e.lin(); rho = sum(co.get(f"z{k}", 0) * dl[k] for k in range(len(dl)))
        if kind == 'p':
            if rho % 2 != 0: return None                     # parity of a counter would alternate between iterations
        elif o:
            if rho < 0: cands.append((e, rho, t))
        elif rho != 0: return None
    cands += [(zs[k], dl[k], 2 if (alt and codes[k] < 2) else 1) for k in range(len(dl)) if dl[k] < 0]
    if not cands: return ('DIVERGE',)
    grp = {}
    for e, rho, t in cands: grp.setdefault((tuple(sorted(e.lin()[0].items())), rho), []).append((e, t))
    if len(grp) != 1: raise Unsupported("several distinct binding loop guards")
    (_, rho), lst = next(iter(grp.items())); e, t = max(lst, key=lambda x: x[1]); m = -rho
    E0 = e.subs({f"z{k}": c0[k] for k in range(len(dl))}) - t; co, c = E0.lin()
    for v, a in co.items():
        if (a / m).denominator != 1: return ('SPLIT', v, int(m))
    J = P.co(math.floor(c / m))
    for v, a in co.items(): J = J + P.v(v) * (a / m)
    allc = counts(snap(st)); newc = [a + J * d for a, d in zip(allc, dl)]
    st.L = [(s, newc[k]) for k, (s, _) in enumerate(st.L)]; st.R = [(s, newc[len(st.L) + k]) for k, (s, _) in enumerate(st.R)]
    rb = g.raw; r0 = rb.subs({f"z{k}": c0[k] for k in range(len(dl))})
    dr = sum((rb.lin()[0].get(f"z{k}", 0) * dl[k] for k in range(len(dl))), F(0))
    st.raw = st.raw + J * r0 + J * (J + 1) * (dr / 2)
    st.hist = [snap(st)]; st.outs = []; st.dirty = alt
    return ('OK', st)
def explore(tab, st0, secq, max_steps=400, max_paths=300, alt=False):
    work, done = [st0], []; sf = step_a if alt else step; CX = CtxA if alt else Ctx
    while work:
        if len(done) + len(work) > max_paths: raise Unsupported("path explosion")
        st = work.pop()
        while True:
            try:
                if alt and st.dirty:
                    nl, nr = a_canon(st.L, st.dom), a_canon(st.R, st.dom); st.L, st.R, st.dirty = nl, nr, False; st.hist = [snap(st)]
                elif not alt: normalize(st)
                if st.steps > max_steps: done.append(('STEP_LIMIT', st)); break
                nst = st.copy(); ctx = CX(dom=st.dom, secq=secq); res = sf(nst, tab, ctx)
            except NeedSplit as ns: work.extend(split_ge(st, ns.e, ns.t)); break
            except NeedPar as np_:
                v = next(v for v, a in np_.e.lin()[0].items() if a % 2 != 0); work.extend(split_mod(st, v, 2)); break
            if res in ('HALT', 'BLANK_SWEEP'): done.append((res, st)); break
            nst.steps += 1; nst.outs.append(ctx.rec); nst.hist.append(snap(nst)); st = nst
            if res == 'SEC': done.append(('SECTION', st)); break
            a = accelerate(st, tab, secq, alt)
            if a is None: continue
            if a[0] == 'SPLIT': work.extend(split_mod(st, a[1], a[2])); break
            if a[0] in ('CYCLE', 'DIVERGE'): done.append((a[0], st)); break
            st = a[1]
    return done
def parse_table(s):
    T = []
    for st in s.split('_'):
        T.append([None if st[3*k:3*k+3] == '---' else (int(st[3*k]), 1 if st[3*k+1] == 'R' else 0, ord(st[3*k+2]) - 65) for k in (0, 1)])
    return T
def family_state(tab, secq, tmpl, lbd=None):          # tmpl: list of (sym, ('c',n)|('v',name)); head = right frontier blank, state secq
    st = St(); st.q = secq
    for s, (k, x) in tmpl:
        if k == 'c': st.L.append((s, P.co(x)))
        else: st.L.append((s, P.v(x))); st.dom[x] = (lbd or {}).get(x, 1); st.orig[x] = P.v(x)
    st.hist = [snap(st)]; st.dirty = ALT; return st

# ======================= v3 pipeline: trace -> sections -> fit -> symbolic derivation -> VCs -> big-int runner =======================
def pick_section(ev):
    """Poincare-section state = rarest right-frontier state whose block signature is stable after 2 transient events (>=6 events)."""
    by = {}
    for e in ev:
        if not e['R']: by.setdefault(e['q'], []).append(e)
    best = None
    for q in sorted(by):
        es = by[q]; sigs = {tuple(s for s, _ in e['L']) for e in es[2:]}
        if len(es) >= 6 and len(sigs) == 1 and (best is None or len(es) < len(by[best])): best = q
    return best

def templates(ev, secq):
    """Families = distinct block signatures at section events; a block count is a constant only if equal over >=3 events, else a variable."""
    g = {}
    for e in ev:
        if e['q'] == secq and not e['R']: g.setdefault(tuple(s for s, _ in e['L']), []).append(e)
    fams = []
    for sig, es in sorted(g.items(), key=lambda kv: kv[1][0]['idx']):
        names, tm = iter("xyzwuvt"), []
        for k, s in enumerate(sig):
            vals = {e['L'][k][1] for e in es}
            tm.append((s, ('c', vals.pop()) if len(es) >= 3 and len(vals) == 1 else ('v', next(names))))
        lbd = {}; bad = False
        for k, (s, (kd, x)) in enumerate(tm):
            if kd == 'v':
                if ALT and s >= 2 and k > 0: bad = True          # an ALT block with a block below has a forced parity class: not modelled
                lbd[x] = 2 if (ALT and s < 2) else 1          # canonical RUN blocks have >=2 cells, ALT blocks >=1
        if bad: SKIPPED.append((sig, len(es))); continue
        fams.append(dict(sig=sig, tm=tm, n=len(es), vars=[t[1][1] for t in tm if t[1][0] == 'v'], lbd=lbd, lb=[lbd[t[1][1]] for t in tm if t[1][0] == 'v']))
    return fams

def fit_modular_vector(pairs):
    """Stage 3: smallest m in {2,3} and coordinate c such that classes (vec[c] mod m) each admit an exact affine vector map."""
    k = len(pairs[0][0])
    for m in (1, 2, 3):
        for c in range(k):
            rules = {}
            for r in range(m):
                cl = [p for p in pairs if p[0][c] % m == r]
                if len(cl) < k + 1: break
                A, b, st = fit_cycle_map(cl)
                if A is None or st != "EXACT": break
                rules[r] = (A, b)
            else: return m, c, rules
    return None

def adopt_family(blocks, lbs):
    """ALT mode: a destination configuration that matches no known family becomes a NEW family (counts that are not constants become variables
    ranging over their guard-derived lower bound upward = a sound superset of the reachable images). Returns None if a variable ALT block would sit above another block."""
    names, tm, lbd, outs = iter("xyzwuvt"), [], {}, []
    for k, (s_, c) in enumerate(blocks):
        if c.is_const(): tm.append((s_, ('c', int(c.const())))); continue
        co, c0 = c.lin()
        if any(a_ < 0 for a_ in co.values()) or (s_ >= 2 and k > 0): return None
        nm = next(names); lbd[nm] = int(max(c0 + sum(a_ * lbs[o] for o, a_ in co.items()), 2 if s_ < 2 else 1)); tm.append((s_, ('v', nm))); outs.append(c)
    vs = [t[1][1] for t in tm if t[1][0] == 'v']
    return dict(sig=tuple(s_ for s_, _ in blocks), tm=tm, n=0, vars=vs, lbd=lbd, lb=[lbd[v] for v in vs], adopted=True), outs

MAX_FAMS, DERIVE_SECS = 10, 15.0               # anti-hang budgets for symbolic derivation
def mk_rules(tab, secq, fams):
    rules = []; fi = 0; t_start = time.perf_counter()
    while fi < len(fams):
        if time.perf_counter() - t_start > DERIVE_SECS: raise Unsupported(f"derivation wall-clock budget {DERIVE_SECS}s exceeded")                        # fams may grow: destinations outside every known family are adopted (ALT mode) and derived too
        fam = fams[fi]
        for kind, st in explore(tab, family_state(tab, secq, fam['tm'], fam['lbd']), secq, alt=ALT):
            gd, mp = [], {}
            for o in fam['vars']:
                p = st.orig[o]
                if p.is_const(): gd.append(('eq', int(p.const())))
                else:
                    (u, a), = p.lin()[0].items(); b = p.const(); gd.append(('cg', a, b, a * st.dom[u] + b)); mp[u] = (P.v(o) - b) * (1 / a)
            r = dict(src=fi, kind=kind, guard=gd, raw=st.raw.subs(mp), dst=None, out=None)
            if kind == 'SECTION':
                sig = tuple(s for s, _ in st.L)
                for dj, dm in enumerate(fams):
                    if dm['sig'] != sig: continue
                    ok, outs = True, []
                    for (s, (kd, x)), (_, cnt) in zip(dm['tm'], st.L):
                        c = cnt.subs(mp)
                        if kd == 'c': ok = ok and c.is_const() and c.const() == x
                        else: outs.append(c)
                    if ok: r['dst'], r['out'] = dj, outs; break
                if r['dst'] is None and ALT and not st.R and len(fams) < MAX_FAMS:
                    blocks = [(s, c.subs(mp)) for s, c in st.L]; lbs = {o: (g[3] if g[0] == 'cg' else g[1]) for o, g in zip(fam['vars'], gd)}
                    ad = adopt_family(blocks, lbs)
                    if ad: fams.append(ad[0]); r['dst'], r['out'] = len(fams) - 1, ad[1]
                if r['dst'] is None: r['kind'], r['esc'] = 'ESCAPE', [(s, c.subs(mp)) for s, c in st.L]
            rules.append(r)
        fi += 1
    return rules

def gstr(vs, gd):
    return " & ".join(f"{o}={g[1]}" if g[0] == 'eq' else f"{o}>={g[3]}" + (f", {o}={g[2] % g[1]} mod {g[1]}" if g[1] != 1 else "") for o, g in zip(vs, gd))
def gtest(g, v): return v == g[1] if g[0] == 'eq' else v >= g[3] and (v - g[2]) % g[1] == 0
def matches(rules, fi, vals): return [r for r in rules if r['src'] == fi and all(gtest(g, v) for g, v in zip(r['guard'], vals))]

def coverage_exact(rules, fi, nv, lbs=None):
    """Guards are products of eventually-periodic unary sets, so checking values 1..T+2M proves exact-one coverage for all values."""
    rs = [r for r in rules if r['src'] == fi]
    T = max([g[1] if g[0] == 'eq' else int(g[3]) for r in rs for g in r['guard']] + [1]); M = 1
    for r in rs:
        for g in r['guard']:
            if g[0] == 'cg': M = lcm(M, int(g[1]))
    lbs = lbs or [1] * nv; T = max(T, max(lbs))
    bad = [v for v in itertools.product(*[range(l, T + 2 * M + 2) for l in lbs]) if len(matches(rules, fi, v)) != 1]
    return not bad, bad[:3], T + 2 * M + 1

def rule_closed(r, fams):
    vs = fams[r['src']]['vars']; lbs = {o: (g[3] if g[0] == 'cg' else g[1]) for o, g in zip(vs, r['guard'])}
    for ci, c in enumerate(r['out']):
        co, c0 = c.lin()
        if any(v < 0 for v in co.values()) or c0 + sum(v * lbs[o] for o, v in co.items()) < fams[r['dst']]['lb'][ci]: return False
    return True
def absorbing(rules, fams, cov):
    """Families whose complete rule set is SECTION-only, lands back in the same family, is exactly covered, and is closed: an inductive invariant."""
    out = set()
    for fi in range(len(fams)):
        rs = [r for r in rules if r['src'] == fi]
        if rs and cov[fi][0] and all(r['kind'] == 'SECTION' and r['dst'] == fi and rule_closed(r, fams) for r in rs): out.add(fi)
    return out

def closure_exact(rules, fams):
    """Every SECTION rule must land inside its destination family's domain (all variable counts >= 1) for ALL guarded inputs."""
    res = []
    for i, r in enumerate(rules):
        if r['kind'] != 'SECTION': continue
        vs = fams[r['src']]['vars']; lbs = {o: (g[3] if g[0] == 'cg' else g[1]) for o, g in zip(vs, r['guard'])}; ok = True
        for ci, c in enumerate(r['out']):
            co, c0 = c.lin(); need = fams[r['dst']]['lb'][ci]
            if any(v < 0 for v in co.values()) or c0 + sum(v * lbs[o] for o, v in co.items()) < need: ok = False
        res.append(ok)
    return all(res), len(res)

def naive_section(tab, secq, blocks, cap=3_000_000):
    """Independent plain-tape TM simulation (no RLE, no symbolic code) from a section configuration to the next section / halt."""
    tape = {}; h = 0
    for c in cells_of(blocks): tape[h] = c; h += 1
    q, steps = secq, 0
    while steps < cap:
        t = tab[q][tape.get(h, 0)]
        if t is None: return 'HALT', steps, None
        w, d, q = t; tape[h] = w; h += 1 if d else -1; steps += 1
        if d == 1 and q == secq and h > max([k for k, v in tape.items() if v] + [-1]):
            ks = [k for k, v in tape.items() if v]; return 'SECTION', steps, "".join(str(tape.get(k, 0)) for k in range(min(ks), max(ks) + 1)) if ks else ""
    return 'CAP', steps, None

def cells_of(blocks):
    """Expand (code,count) blocks (bottom->top = tape left->right) into cells; code 2/3 = alternating run whose NEAREST (rightmost) cell is code-2."""
    out = []
    for s_, n in blocks:
        n = int(n)
        if s_ < 2: out += [s_] * n
        else: a = s_ - 2; out += [a if (n - 1 - j) % 2 == 0 else 1 - a for j in range(n)]
    return out
def canon_events(ev):
    for e in ev:
        if e['trunc']: continue
        for k in ('L', 'R'): e[k] = [(c, int(n.const())) for c, n in a_canon([(c, P.co(n)) for c, n in e[k]], {})]

def ev_poly(p, env): return p.subs({k: P.co(v) for k, v in env.items()}).const()

def diff_test(tab, secq, fams, rules, per_rule=3, grid=(12, 26)):
    """Differential test: derived formula vs plain-tape simulation on sampled points of every rule's guard region (evidence, not proof)."""
    out = {}
    for fi, fam in enumerate(fams):
        nv = len(fam['vars']); lbv = fam['lb']; rng = [range(lbv[0], lbv[0] + (grid[0] if nv > 1 else grid[1]))] + [range(lbv[i], lbv[i] + grid[1]) for i in range(1, nv)]
        for vals in itertools.product(*rng):
            ms = matches(rules, fi, vals)
            if len(ms) == 1: out.setdefault(id(ms[0]), (ms[0], []))[1].append(vals)
    rep = []
    for r, pts in out.values():
        pts = [pts[0], pts[len(pts) // 2], pts[-1]][:per_rule]; fam = fams[r['src']]; ok = True
        for vals in pts:
            env = dict(zip(fam['vars'], vals)); it = iter(vals); blocks = [(s, x if k == 'c' else env[x]) for s, (k, x) in fam['tm']]
            kind, steps, tp = naive_section(tab, secq, blocks); raw = ev_poly(r['raw'], env)
            if r['kind'] == 'HALT': ok = ok and kind == 'HALT' and steps == raw
            elif r['kind'] == 'SECTION':
                dm = fams[r['dst']]; oi = iter(r['out'])
                pred = "".join(map(str, cells_of([(s, x if k == 'c' else ev_poly(next(oi), env)) for s, (k, x) in dm['tm']]))).strip('0')   # blank padding is not part of the tape
                ok = ok and kind == 'SECTION' and steps == raw and tp == pred
            elif r['kind'] == 'ESCAPE':                 # lands outside every trace-derived family: still checked against the plain tape
                pred = "".join(map(str, cells_of([(s_, ev_poly(c_, env)) for s_, c_ in r['esc']]))).strip('0')
                ok = ok and kind == 'SECTION' and steps == raw and tp == pred
            else: ok = None            # STEP_LIMIT / CYCLE / DIVERGE: no closed-form rule was derived for this region
        rep.append((r, ok, len(pts)))
    return rep

def p2py(p, names):
    D = 1
    for v in p.d.values(): D = lcm(D, v.denominator)
    ts = []
    for k, v in p.d.items():
        mono = "*".join("*".join([n] * e) for n, e in k); c = int(v * D); ts.append(f"({c})" + (f"*{mono}" if mono else ""))
    return (f"(({'+'.join(ts) or '0'})//{D})" if D > 1 else f"({'+'.join(ts) or '0'})")

def compile_runner(rules, fams):
    """Auto-compile the VERIFIED rule table into straight-line Python big-int code: step(f,a,b) -> (f2,a2,b2,draw) | 'HALT' | None."""
    L = ["def step(f,a,b):"]
    for fi, fam in enumerate(fams):
        vs = fam['vars']; L.append(f"  if f=={fi}:"); L.append("    pass" if not vs else f"    {', '.join(vs)} = " + ("a, b" if len(vs) == 2 else "a"))
        for r in [r for r in rules if r['src'] == fi]:
            cd = []
            for o, g in zip(vs, r['guard']):
                cd.append(f"{o}=={g[1]}" if g[0] == 'eq' else f"{o}>={int(g[3])}" + (f" and ({o}-{int(g[2])})%{int(g[1])}==0" if g[1] != 1 else ""))
            if r['kind'] == 'HALT': L.append(f"    if {' and '.join(cd) or 'True'}: return 'HALT'"); continue
            if r['kind'] != 'SECTION': continue
            o2 = [p2py(c, vs) for c in r['out']] + ["0"] * (2 - len(r['out']))
            L.append(f"    if {' and '.join(cd) or 'True'}: return ({r['dst']}, {o2[0]}, {o2[1]}, {p2py(r['raw'], vs)})")
    L.append("  return None"); src = "\n".join(L); ns = {}; exec(src, ns); return ns['step'], src

def initial_section(tab, secq, fams):
    (kind, st), = explore(tab, St_blank(), secq, alt=ALT); assert kind == 'SECTION', kind
    sig = tuple(s for s, _ in st.L)
    for fi, fm in enumerate(fams):
        if fm['sig'] == sig:
            vals = [int(c.const()) for (s, (k, _)), (_, c) in zip(fm['tm'], st.L) if k == 'v']
            if all(k == 'v' or int(c.const()) == x for (s, (k, x)), (_, c) in zip(fm['tm'], st.L)): return fi, vals + [0] * (2 - len(vals)), int(st.raw.const())
    raise Unsupported("first section outside every family")
def St_blank():
    s = St(); s.hist = [snap(s)]; return s

def run_bigint(stepf, f, a, b, raw, budget=2.0, cap=None):
    t0 = time.perf_counter(); n = 0; status = "BUDGET_EXHAUSTED"
    while True:
        if (n & 31) == 0 and time.perf_counter() - t0 >= budget: break
        if cap is not None and n >= cap: status = "CAP"; break
        r = stepf(f, a, b)
        if r == 'HALT': status = "HALT_REACHED"; break
        if r is None: status = "NO_RULE_MATCHED(domain escape)"; break
        f, a, b, dr = r; raw += dr; n += 1
    return dict(status=status, rules=n, f=f, a=a, b=b, raw=raw, secs=time.perf_counter() - t0)

def log10i(n):
    bl = n.bit_length()
    return math.log10(n) if bl < 1000 else (bl - 64) * math.log10(2) + math.log10(n >> (bl - 64))

def halting_cegis(rules, fams, stepf):
    """Is 'never HALT' provable by an inductive invariant? Z3 over unbounded Int if available, else a bounded probe that only EXHIBITS CTIs."""
    excl = []
    if HAVE_Z3:
        f, p, q, f2, p2, q2 = z3.Ints('f p q f2 p2 q2'); dom = lambda F_, A_, B_: z3.Or(z3.And(F_ == 0, A_ >= 1, B_ == 0), z3.And(F_ == 1, A_ >= 1, B_ >= 1))
        def gz(r, vs): return z3.And(*[(v == g[1]) if g[0] == 'eq' else (z3.And(v >= int(g[3]), (v - int(g[2])) % int(g[1]) == 0) if g[1] != 1 else v >= int(g[3])) for v, g in zip(vs, r['guard'])])
        def lz(c, vs, den):
            co, c0 = c.lin(); return sum(int(a_ * den) * vs[o] for o, a_ in co.items()) + int(c0 * den)
        T, H = [], []
        for r in rules:
            vs = [p, q][:len(r['guard'])]; names = fams[r['src']]['vars']; env = dict(zip(names, vs))
            if r['kind'] == 'HALT': H.append(z3.And(f == r['src'], gz(r, vs)))
            if r['kind'] == 'SECTION':
                den = 1
                for c in r['out']:
                    for v_ in c.d.values(): den = lcm(den, v_.denominator)
                o2 = [z3.Int(f'o{i}') for i in range(2)]; outs = list(r['out']) + [P.co(0)] * (2 - len(r['out']))
                T.append(z3.And(f == r['src'], gz(r, vs), f2 == r['dst'], *[den * (p2, q2)[i] == lz(outs[i], env, den) for i in range(2)]))
        hs = z3.Or(*H) if H else z3.BoolVal(False); log = []
        for it in range(MAX_ITERS):
            inv = lambda F_, A_, B_: z3.And(dom(F_, A_, B_), *[z3.Not(z3.And(F_ == e[0], A_ == e[1], B_ == e[2])) for e in excl])
            s = z3.Solver(); s.set("timeout", TIMEOUT_MS)
            s.add(inv(f, p, q), z3.Not(hs), z3.Or(*T), z3.Or(z3.Not(inv(f2, p2, q2)), z3.substitute(hs, (f, f2), (p, p2), (q, q2))))
            res = s.check(); log.append(str(res))
            if res == z3.unsat: return "INDUCTIVE (never-HALT proven)", log, excl
            if res == z3.unknown: return "UNKNOWN(z3 timeout)", log, excl
            m = s.model(); excl.append(tuple(m.eval(v, model_completion=True).as_long() for v in (f, p, q)))
        return f"NOT_PROVEN(CEGIS exhausted {MAX_ITERS} refinements; CTIs={excl})", log, excl
    for it in range(MAX_ITERS):
        found = None
        for fi, fm in enumerate(fams):
            for v in itertools.product(*[range(1, 40)] * len(fm['vars'])):
                a, b = (v + (0,))[:2]; s_ = (fi, a, b)
                if s_ in excl or stepf(fi, a, b) in ('HALT', None): continue
                f2_, a2, b2, _ = stepf(fi, a, b)
                if (f2_, a2, b2) in excl or stepf(f2_, a2, b2) == 'HALT': found = s_; break
            if found: break
        if not found: break
        excl.append(found)
    return f"Z3_UNAVAILABLE: bounded probe CTIs (fam,a,b)={excl} (valid witnesses that never-HALT-invariant 'not at a halting section' is NOT inductive; no proof either way)", [], excl

def z3_meta_vcs(rules, fams):
    """Z3 side-conditions on the derived rule table over unbounded Int: exact-one coverage and closure. (Skipped when z3 is absent.)"""
    out = []
    for fi, fam in enumerate(fams):
        vs = [z3.Int(o) for o in fam['vars']]; dom = [v >= l for v, l in zip(vs, fam['lb'])]
        def gz(r): return z3.And(*[(v == g[1]) if g[0] == 'eq' else (z3.And(v >= int(g[3]), (v - int(g[2])) % int(g[1]) == 0) if g[1] != 1 else v >= int(g[3])) for v, g in zip(vs, r['guard'])])
        rs = [r for r in rules if r['src'] == fi]; s = z3.Solver(); s.set("timeout", TIMEOUT_MS); s.add(*dom, *[z3.Not(gz(r)) for r in rs])
        out.append((f"F{fi} coverage", str(s.check())))
        for i, j in itertools.combinations(range(len(rs)), 2):
            s = z3.Solver(); s.set("timeout", TIMEOUT_MS); s.add(*dom, gz(rs[i]), gz(rs[j]))
            if s.check() != z3.unsat: out.append((f"F{fi} exclusivity {i},{j}", "NOT unsat")); break
        else: out.append((f"F{fi} exclusivity", "unsat"))
        for r in rs:
            if r['kind'] != 'SECTION': continue
            env = dict(zip(fam['vars'], vs)); s = z3.Solver(); s.set("timeout", TIMEOUT_MS); conds = []
            for c in r['out']:
                co, c0 = c.lin(); den = lcm(1, *[x.denominator for x in list(co.values()) + [c0]])
                conds.append(sum(int(a_ * den) * env[o] for o, a_ in co.items()) + int(c0 * den) >= den * fams[r['dst']]['lb'][len(conds)])
            s.add(*dom, gz(r), z3.Not(z3.And(*conds))); out.append((f"F{fi} closure {gstr(fam['vars'], r['guard'])}", str(s.check())))
    return out

def pipeline(path, label, run_budget=None):
    global ALT
    SKIPPED.clear()
    ev, table = parse_rle_trace(path); tab = parse_table(table)
    ALT = any(c >= 2 for e in ev for c, _ in e['L'] + e['R'])
    if ALT: canon_events(ev)
    print(f"\n===== {label}: {table}  (trace {path}: {len(ev)} right-frontier sections) =====")
    sq = pick_section(ev)
    if sq is None: return print("no stable Poincare-section state found: NO PROOF ATTEMPTED")
    secq = ord(sq) - 65
    try: fams = templates(ev, sq)
    except Unsupported as e_: print(f"  SYMBOLIC DERIVATION UNSUPPORTED: {e_}"); return stage3_vector(path) if ALT else None
    print(f"Stage 1 section state (auto): {sq}; families (auto-templated from trace): " + "; ".join(f"F{i}: {'|'.join(('%d^%s' % (s, v if k=='c' else v)) for s,(k,v) in fm['tm'])} [{fm['n']} events]" for i, fm in enumerate(fams)))
    if ALT: print("  ALT mode: period-2 macro-block tokens (code 2/3 = alternating run, nearest cell 0/1) -> ALT-aware symbolic executor + canonical block form")
    big = max(fams, key=lambda fm: fm['n']); bi = fams.index(big); es = [e for e in ev if e['q'] == sq and not e['R']]
    vec_ = lambda e: [e['L'][k][1] for k, (s, (kd, _)) in enumerate(big['tm']) if kd == 'v']
    sg = lambda e: tuple(s for s, _ in e['L']) == big['sig']
    pairs = [(vec_(a), vec_(b)) for a, b in zip(es, es[1:]) if sg(a) and sg(b)]
    fit = fit_modular_vector(pairs) if len(pairs) >= 4 else None
    if fit:
        m, c, fr = fit; print(f"Stage 3 trace fit on F{bi} ({len(pairs)} samples): classes by {big['vars'][c]} mod {m}")
        for r_, (A, b) in sorted(fr.items()): print(f"   {big['vars'][c]}={r_} mod {m}: " + "; ".join(fmt_rec(A, b)))
    else: print("Stage 3 trace fit: none in m{2,3}")
    t0 = time.perf_counter()
    try: rules = mk_rules(tab, secq, fams)
    except Unsupported as e:
        print(f"SYMBOLIC DERIVATION UNSUPPORTED: {e}  -> no symbolic proof")
        if ALT: print("  falling back to the trace-fitted vector proof (NOT symbolically grounded):"); return stage3_vector(path)
        return
    print(f"Symbolic derivation from the raw table: {len(rules)} guarded paths in {time.perf_counter()-t0:.2f}s (exact; counts are Z-linear, steps are polynomial)")
    for i, r in enumerate(rules):
        vs = fams[r['src']]['vars']; rhs = (f"F{r['dst']}(" + ", ".join(map(repr, r['out'])) + ")") if r['kind'] == 'SECTION' else r['kind'] if r['kind'] != 'ESCAPE' else f"ESCAPE {r['esc']}"
        print(f"  [{i:2}] F{r['src']} if {gstr(vs, r['guard'])}: -> {rhs}   raw+= {r['raw']}")
    kinds = {r['kind'] for r in rules}; halts = [i for i, r in enumerate(rules) if r['kind'] == 'HALT']
    cov = [coverage_exact(rules, fi, len(fm['vars']), fm['lb']) for fi, fm in enumerate(fams)]; clo = closure_exact(rules, fams)
    print(f"VC coverage/exclusivity (exact, finite-representative proof): {[c[0] for c in cov]}   closure (all SECTION rules land in a family domain): {clo[0]} over {clo[1]} rules")
    print("path kinds:", sorted(kinds), "| HALT paths:", halts or "none")
    if HAVE_Z3:
        for k_, v_ in z3_meta_vcs(rules, fams): print(f"  Z3 VC {k_}: {v_}")
    else: print("  Z3 VCs (coverage/exclusivity/closure over unbounded Int): NOT RUN (z3 not installed); exact fallback above is not Z3")
    rep = diff_test(tab, secq, fams, rules); bad = [rules.index(r) for r, ok, n in rep if ok is False]; und = [rules.index(r) for r, ok, n in rep if ok is None]
    print(f"Differential test vs independent plain-tape TM simulation: {len(rep)} rules sampled ({sum(n for _,_,n in rep)} points): " + ("ALL derived rules EXACT (raw steps + resulting tape)" if not bad else f"MISMATCH in rules {bad}") + (f"; rules {und} are UNDERIVED (symbolic step limit: nested loops not accelerable)" if und else ""))
    if fit:
        for i, r in enumerate(rules):
            if r['src'] != bi or r['kind'] != 'SECTION' or r['dst'] != bi: continue
            g = r['guard'][c]; vs = big['vars']
            res_ = None if g[0] == 'eq' else (int(g[2]) % m if g[1] % m == 0 else None)
            if g[0] == 'eq': res_ = g[1] % m
            if res_ is None and all(repr(fit[2][k_][0]) == repr(fit[2][0][0]) and fit[2][k_][1] == fit[2][0][1] for k_ in fit[2]): res_ = 0   # all classes share one map
            if res_ is None or res_ not in fit[2]: print(f"  fit-vs-derived [{i}]: guard does not fix the fitted class -> UNVERIFIED"); continue
            A, b = fit[2][res_]; env = {o: (P.co(g_[1]) if g_[0] == 'eq' else P.v(o)) for o, g_ in zip(vs, r['guard'])}
            fitted = [sum((A[j][k] * env[vs[k]] for k in range(len(vs))), P()) + b[j] for j in range(len(vs))]
            print(f"  fit-vs-derived [{i}] ({gstr(vs, r['guard'])}): " + ("MATCH (polynomial identity)" if all(a_ == b_ for a_, b_ in zip(fitted, r['out'])) else "MISMATCH"))
    nonhalt_ok = not halts and kinds <= {'SECTION'} and all(c[0] for c in cov) and clo[0] and not bad
    if nonhalt_ok: print("NON-HALTING VERDICT: NONHALT_PROVEN_INDUCTIVE (no HALT path; every guarded path returns to a section inside the closed family set; derivation trusted + differentially validated; "
                         + ("Z3 VCs above" if HAVE_Z3 else "Z3 NOT RUN - exact fallback used") + ")")
    if nonhalt_ok and '---' not in table and 'Z' not in table: print("  NOTE: this table has NO halting transition at all, so non-halting is trivially true syntactically; the proof only certifies the rule system is closed/complete.")
    stepf, src = compile_runner(rules, fams)
    if not nonhalt_ok and not halts and not bad and not und:
        try:
            fi0, v0, raw0 = initial_section(tab, secq, fams); f_, a_, b_ = fi0, v0[0], v0[1]; ab = absorbing(rules, fams, cov); trail = []; verdict = None
            for _ in range(500):
                trail.append(f"F{f_}({a_}" + (f",{b_})" if len(fams[f_]['vars']) > 1 else ")"))
                if f_ in ab: verdict = True; break
                rr = stepf(f_, a_, b_)
                if rr in (None, 'HALT'): verdict = False; break
                f_, a_, b_, _d = rr
            print(f"Reachability from the BLANK-TAPE start: {' -> '.join(trail[:8])}{' ...' if len(trail) > 8 else ''}")
            if verdict: print(f"NON-HALTING VERDICT: NONHALT_PROVEN_INDUCTIVE from the blank-tape start (reaches absorbing family F{f_}: all its rules are exactly-covered, closed, differentially validated, no HALT; Z3 NOT RUN - exact fallback used; other families' ESCAPE/underived paths are unreachable from this start)")
            else: print("  no absorbing family reached from the start: NO non-halting proof")
        except (Unsupported, AssertionError, TypeError, ValueError) as e_: print(f"  reachability analysis not possible: {e_}")
    if halts:
        v, log, ex = halting_cegis(rules, fams, stepf); print("HALTING VERDICT:", v)
    if run_budget:
        fi, vals, raw0 = initial_section(tab, secq, fams); print(f"Auto-compiled big-int runner (start: F{fi}{tuple(vals[:len(fams[fi]['vars'])])}, raw={raw0}):"); print("   " + src.replace("\n", "\n   "))
        pre = run_bigint(stepf, fi, vals[0], vals[1], raw0, 1e9, cap=8); sec_raw = [raw0]; f_, a_, b_ = fi, vals[0], vals[1]; r_ = raw0
        for _ in range(8):
            rr = stepf(f_, a_, b_)
            if rr in (None, 'HALT'): break                 # underived region / halting section: validate only the derived prefix
            f_, a_, b_, d_ = rr; r_ += d_; sec_raw.append(r_)
        nv = []; q_ = secq
        blocks = []; tp = {}; h = 0; q_ = 0; steps = 0; cnt = 0
        while cnt < len(sec_raw):                              # plain-tape run from the BLANK tape; compare raw step at each section
            t = tab[q_][tp.get(h, 0)]; w, d, q_ = t; tp[h] = w; h += 1 if d else -1; steps += 1
            if d == 1 and q_ == secq and h > max([k for k, v in tp.items() if v] + [-1]): nv.append(steps); cnt += 1
        print(f"Runner raw-steps at first {len(sec_raw)} sections {sec_raw} vs plain-tape TM from blank tape {nv}: " + ("EXACT" if sec_raw == nv else "MISMATCH"))
        r = run_bigint(stepf, fi, vals[0], vals[1], raw0, run_budget)
        big_v = max(r['a'], r['b']); print(f"BIG-INT RUN ({run_budget}s budget): status={r['status']}  macro-rules executed={r['rules']}  wall={r['secs']:.2f}s")
        print(f"   final family F{r['f']}: x (counter block)={r['a']}  y (big block) bit_length={r['b'].bit_length() if r['f']==1 else r['a'].bit_length()}")
        print(f"   equivalent raw TM steps: bit_length={r['raw'].bit_length()} ~ 10^{log10i(r['raw']):.1f}  (exact big-int from the derived step polynomials)")
    return rules, fams

def holdout_hook(path, idx=0, engine="./rle_engine"):
    """Stage 1+2 (C++) then Stage 3 symbolic derivation on one exported BB(6) holdout table."""
    import subprocess, os
    tabs = [l.strip() for l in open(path) if l.strip()]; tab = tabs[idx]; name = f"holdout{idx+1}"
    if os.path.exists(f"outputs/traces/trace_{name}.txt"): os.remove(f"outputs/traces/trace_{name}.txt")
    out = subprocess.run([engine, "--one", name, tab, "30000"], capture_output=True, text=True, timeout=60).stdout
    print(f"[holdout #{idx+1}] {tab}\n" + out.rstrip())
    if "FOLD_NONHALT" in out:        # Stage 2 stopped early on an affine fold: rerun WITHOUT folding to obtain a long section trace for Stage 3
        out = subprocess.run([engine, "--one", name, tab, "30000", "nofold"], capture_output=True, text=True, timeout=60).stdout; print("  [rerun without fold for trace] " + out.splitlines()[0][:200])
    if not os.path.exists(f"outputs/traces/trace_{name}.txt"): return print("  engine resolved it (no unresolved trace); Stage 3 not needed")
    if pipeline(f"outputs/traces/trace_{name}.txt", f"BB(6) holdout #{idx+1}", run_budget=2.0) is None:       # Stage 3 only reads RIGHT-frontier sections:
        mir = "_".join("".join(e if e == "---" else e[0] + {"L": "R", "R": "L"}[e[1]] + e[2] for e in (st[0:3], st[3:6])) for st in tab.split("_"))
        mn = name + "m"; print(f"  mirrored machine (L<->R reflection symmetry, identical behaviour): {mir}")
        out = subprocess.run([engine, "--one", mn, mir, "30000", "nofold"], capture_output=True, text=True, timeout=60).stdout; print(out.rstrip())
        if os.path.exists(f"outputs/traces/trace_{mn}.txt"): pipeline(f"outputs/traces/trace_{mn}.txt", f"BB(6) holdout #{idx+1} (mirrored)", run_budget=2.0)

if __name__ == "__main__":
    if "--holdout" in sys.argv:
        a = sys.argv; f = a[a.index("--holdout") + 1] if a.index("--holdout") + 1 < len(a) and not a[a.index("--holdout") + 1].startswith("--") else "bb6_holdouts.txt"
        holdout_hook(f, int(a[a.index("--index") + 1]) if "--index" in a else 0); sys.exit(0)
    print(f"z3 available: {HAVE_Z3}")
    tr = collatz_trace(27)
    print(f"Collatz trace x0=27: {len(tr)} states, last={tr[-1]}")
    xs, ys = [t[0] for t in tr], [t[1] for t in tr]
    print(stage3("Collatz x-register", xs))
    ydelta = {r: set(y2 - y for x, y, y2 in ((a[0], a[1], b[1]) for a, b in zip(tr, tr[1:])) if x % 2 == r) for r in (0, 1)}
    print("Collatz y-register: y'-y per class (x mod 2) =", {r: sorted(v) for r, v in ydelta.items()})
    for f in sorted(glob.glob("outputs/traces/trace_bouncer_s1.txt")): stage3_vector(f)            # v2 trace-fitted proof (kept)
    pipeline("outputs/traces/trace_bouncer_s1.txt", "4-state bouncer, symbolically grounded")
    pipeline("outputs/traces/trace_antihydra.txt", "Antihydra (standard table, F0 undefined = HALT)", run_budget=2.0)
    pipeline("outputs/traces/trace_antihydra_user.txt", "Antihydra with the user-supplied F0=0RD table")
