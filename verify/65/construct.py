"""Audit 65: independent implementation of Report 63's G_g and G_e support constructions.

Built only from the prose of Report 63 (scratch/63 not opened). Exact sets and
integers, runtime check() (survives python -O). Each observed kernel is a
closure that receives ONLY its parents' values:
  G_g:  A(y,z)  B(a,x)  C(b,y,x)  D(b,c,z,x)
  G_e:  A(y,z)  B(a,w,v)  C(b,y,w)  D(b,c,z,v)
Static construction tables (rows, columns, R, ...) are fixed data, not parents.
D returns the full fiber {d : (dec,b,c,d) in S}: a uniform draw from it is the
same as an extra uniform coordinate of Z read only by D.
Every "arbitrary" choice the proof allows is made adversarially at random
(tie-break of h, injections, owners, fillers, i0, fallback outputs).
"""
import itertools


class CheckError(Exception):
    pass


def check(cond, msg=""):
    if not cond:
        raise CheckError(msg)


class Memo:
    """A fixed (memoized) random choice per key: keeps kernels functions."""

    def __init__(self, rng):
        self.rng, self.m = rng, {}

    def pick(self, key, options):
        options = sorted(options)
        check(options, f"empty options at {key}")
        if key not in self.m:
            self.m[key] = self.rng.choice(options)
        v = self.m[key]
        check(v in options, "memo drift")
        return v


def analyze(S):
    As = sorted({t[0] for t in S})
    Bs = sorted({t[1] for t in S})
    R = {a: {b: set() for b in Bs} for a in As}
    fib = {}
    for (a, b, c, d) in S:
        R[a][b].add(c)
        fib.setdefault((a, b, c), set()).add(d)
    L = {a: {b for b in Bs if R[a][b]} for a in As}
    return As, Bs, R, L, fib


def build(S, rng, mut=frozenset(), cycle=False, stats=None):
    """Return the static construction for G_g / G_e (shared rows and columns)."""
    As, Bs, R, L, fib = analyze(S)
    anchors = {a for a in As if len(L[a]) == 1}
    G = {b: set() for b in Bs}
    for a in anchors:
        (b,) = L[a]
        G[b] |= R[a][b]
    mx = max(len(G[b]) for b in Bs)
    h = rng.choice([b for b in Bs if len(G[b]) == mx])
    primary = [a for a in As if h in L[a]]
    outer = [a for a in As if h not in L[a] and len(L[a]) >= 2]
    npanch = [a for a in As if h not in L[a] and len(L[a]) == 1]
    check(len(primary) + len(outer) + len(npanch) == len(As))
    hanch = {a for a in primary if L[a] == {h}}
    I = sorted(set().union(*(R[a][h] for a in primary)))
    check(I, "no primary index")
    Q = {i: sorted(a for a in primary if i in R[a][h]) for i in I}
    grounded = set(G[h])
    check(grounded <= set(I))
    for i in grounded:
        check(set(Q[i]) & hanch, "grounded without h-anchor")
    others = [b for b in Bs if b != h]
    # injections G_b -> G_h
    P = {i: {} for i in grounded}
    for b in others:
        check(len(G[b]) <= len(grounded))
        tg = rng.sample(sorted(grounded), len(G[b]))
        for j, i in zip(sorted(G[b]), tg):
            check(b not in P[i])
            P[i][b] = j
    owners = {}  # grounded atom -> list of owners
    for a in npanch:
        (b,) = L[a]
        for j in R[a][b]:
            owners.setdefault((b, j), []).append(a)
    U, wild = {}, {}
    for i in I:
        if i in grounded:
            continue
        for b in others:
            inter = set(G[b])
            for a in Q[i]:
                inter &= R[a][b]
            if "U_noint" in mut:
                inter = set(G[b]) & set().union(*(R[a][b] for a in Q[i]))
            U[i, b] = inter
            w = (not inter) or any(R[a][b] - inter for a in Q[i])
            if "no_wild" in mut and inter:
                w = False
            wild[i, b] = w
    # rows: (i, pins dict, mark)
    rows = []
    for i in I:
        if i in grounded:
            rows.append((i, {}, None))
            if P[i]:
                rows.append((i, dict(P[i]), None))
        else:
            lists = []
            for b in others:
                st = [("pin", j) for j in sorted(U[i, b])]
                if wild[i, b]:
                    st.append(("wild",))
                check(st, "empty state list")
                lists.append(st)
            if not others:
                combos = [()]
            elif cycle:
                n = max(len(s) for s in lists)
                combos = [tuple(s[k % len(s)] for s in lists) for k in range(n)]
            else:
                combos = list(itertools.product(*lists))
            for combo in combos:
                pins = {b: s[1] for b, s in zip(others, combo) if s[0] == "pin"}
                rows.append((i, pins, None))
    if grounded and "i0_ungrounded" not in mut:
        i0 = rng.choice(sorted(grounded))
    elif "i0_ungrounded" in mut and set(I) - grounded:
        i0 = rng.choice(sorted(set(I) - grounded))
    else:
        i0 = rng.choice(I)
    for t in outer:
        rows.append((i0, {}, t))

    def filler(i, block):
        if i in grounded:
            return rng.choice(sorted(set(Q[i]) & hanch))
        if block is None or "fill_any" in mut:
            return rng.choice(Q[i])
        b, j = block
        if j not in U[i, b]:
            cands = [a for a in Q[i] if j not in R[a][b]]
            check(cands, "filler case 1 empty")
        elif wild[i, b]:
            cands = [a for a in Q[i] if R[a][b] - U[i, b]]
            check(cands, "filler case 2 empty")
        else:
            cands = Q[i]
        return rng.choice(cands)

    cols = []  # (p dict, block, owner, mark, kind)
    for i in I:
        for a in Q[i]:
            block = owner = None
            if i in grounded:
                bad = sorted((b, j) for b, j in P[i].items()
                             if b in L[a] and j not in R[a][b])
                if stats is not None and len(bad) >= 2:
                    stats["multi_bad"] = stats.get("multi_bad", 0) + 1
                if bad and "no_target_block" not in mut:
                    block = rng.choice(bad)
                    owner = rng.choice(owners[block])
            p = {k: filler(k, block) for k in I if k != i}
            p[i] = a
            cols.append((p, block, owner, None, "target"))
    for a in npanch:
        (b,) = L[a]
        for j in sorted(R[a][b]):
            block = (b, j)
            p = {k: filler(k, block) for k in I}
            cols.append((p, block, a, None, "anchor"))
    for t in outer:
        p = {k: filler(k, None) for k in I}
        cols.append((p, None, None, t, "outer"))
    # request alphabet
    flex_primary = [a for a in primary if len(L[a]) >= 2]
    X = [None]
    X += [("div", a, b, c) for a in flex_primary for b in sorted(L[a]) if b != h
          for c in sorted(R[a][b])]
    X += [("out", t, b, c) for t in outer for b in sorted(L[t]) for c in sorted(R[t][b])]
    if stats is not None:
        st = stats
        st["outer"] = st.get("outer", 0) + (1 if outer else 0)
        if not grounded and outer:
            st["Gh_empty_outer"] = st.get("Gh_empty_outer", 0) + 1
        if any(len(v) >= 2 for v in owners.values()):
            st["shared_tag"] = st.get("shared_tag", 0) + 1
        blocked_exist = any(c[1] is not None for c in cols)
        if blocked_exist:
            if any(U[k] and wild[k] for k in U):
                st["ungr_U_wild_blocked"] = st.get("ungr_U_wild_blocked", 0) + 1
            if any(U[k] and not wild[k] for k in U):
                st["ungr_U_nowild_blocked"] = st.get("ungr_U_nowild_blocked", 0) + 1
            # ungrounded row pinning a grounded atom that some column blocks
            blk = {c[1] for c in cols if c[1] is not None}
            if any(r[0] not in grounded and any((b, j) in blk for b, j in r[1].items())
                   for r in rows):
                st["ungr_row_owner"] = st.get("ungr_row_owner", 0) + 1
    return dict(As=As, Bs=Bs, R=R, L=L, fib=fib, h=h, primary=set(primary),
                outer=set(outer), npanch=set(npanch), I=I, Q=Q, grounded=grounded,
                U=U, wild=wild, rows=rows, cols=cols, X=X, mut=mut)


def kernels_gg(K, memo, flags):
    """Return (A,B,C,D) kernels; each closure sees only its parent values."""
    rows, cols, R, L, fib, h, U = K["rows"], K["cols"], K["R"], K["L"], K["fib"], K["h"], K["U"]
    primary, outer, grounded, mut = K["primary"], K["outer"], K["grounded"], K["mut"]
    anyC = sorted({c for (_, _, c) in fib})
    # D's fallback on an input with empty fiber: some d must still be output;
    # model "arbitrary" as every d in the alphabet (each gives an event outside S
    # whenever the emitted triple is infeasible).
    Dall = set().union(*fib.values())

    def A(y, z):
        i, pins, mark = rows[y]
        p, block, owner, cmark, _ = cols[z]
        if mark is not None and mark == cmark and "A_nomark" not in mut:
            return mark
        if block is not None and pins.get(block[0]) == block[1] and "A_noblock" not in mut:
            return owner
        return p[i]

    def B(a, x):
        if a in primary:
            if x is not None and x[0] == "div" and x[1] == a:
                return x[2]
            return h
        if a not in outer:
            (b,) = L[a]
            return b
        if x is not None and x[0] == "out" and x[1] == a:
            return x[2]
        avoid = x[2] if (x is not None and x[0] == "div" and "B_noavoid" not in mut) else None
        return memo.pick(("B", a, avoid), [b for b in L[a] if b != avoid])

    def C(b, y, x):
        i, pins, mark = rows[y]
        if b == h:
            return i
        if b in pins:
            return pins[b]
        if x is not None and x[0] == "div" and x[2] == b:
            a, c = x[1], x[3]
            if i in grounded or "C_noprefer" in mut:
                chosen = R[a][b]
            else:
                diff = R[a][b] - U[i, b]
                chosen = diff if diff else R[a][b]
            if c in chosen:
                return c
            return memo.pick(("C", y, b, a), chosen)
        if mark is None or not R[mark][b]:
            flags["C_unreach"] = True
            return anyC[0]
        t = mark
        if x is not None and x[0] == "out" and x[1] == t and x[2] == b:
            return x[3]
        return memo.pick(("Ct", y, b), R[t][b])

    def D(b, c, z, x):
        p, block, owner, cmark, _ = cols[z]
        if b == h:
            if c not in p:
                flags["D_unreach"] = True
                return Dall, None
            a = p[c]
        elif "D_order" in mut and x is not None and x[0] == "div" and x[2] == b:
            a = x[1]
        elif block == (b, c) and "D_noblock" not in mut:
            a = owner
        elif x is not None and x[0] == "div" and x[2] == b:
            a = x[1]
        elif cmark is not None:
            a = cmark
        else:
            flags["D_unreach"] = True
            return Dall, None
        return fib.get((a, b, c)) or Dall, a

    return A, B, C, D


def run_gg(S, rng, mut=frozenset(), cycle=False, stats=None, strict=True):
    """Enumerate all (y,z,x). Return (ok, n_tuples, reason)."""
    K = build(S, rng, mut, cycle, stats)
    memo, flags = Memo(rng), {}
    A, B, C, D = kernels_gg(K, memo, flags)
    gen, n = set(), 0
    for y in range(len(K["rows"])):
        for z in range(len(K["cols"])):
            a = A(y, z)
            for x in K["X"]:
                b = B(a, x)
                c = C(b, y, x)
                ds, dec = D(b, c, z, x)
                n += 1
                if strict:
                    check(c in K["R"][a][b], f"infeasible triple {(a, b, c)} at {(y, z, x)}")
                    check(dec == a, f"decode {dec} != {a} at {(y, z, x)}")
                for d in ds:
                    gen.add((a, b, c, d))
    if strict:
        check(not flags, f"unreachable branch reached: {flags}")
    ok = gen == set(S)
    if strict:
        check(ok, f"support mismatch: missing {sorted(set(S) - gen)[:5]} extra {sorted(gen - set(S))[:5]}")
    return ok, n, K


def ge_condition(K):
    """Report 63's sufficient condition for the split-request G_e simulation."""
    h = K["h"]
    divb = set()
    for a in K["primary"]:
        if len(K["L"][a]) >= 2:
            divb |= K["L"][a] - {h}
    for t in K["outer"]:
        Lt = K["L"][t]
        if len(Lt) <= 2 and Lt <= divb:
            return False
    return True


def kernels_ge(K, memo, flags):
    rows, cols, R, L, fib, h, U = K["rows"], K["cols"], K["R"], K["L"], K["fib"], K["h"], K["U"]
    primary, outer, grounded, mut = K["primary"], K["outer"], K["grounded"], K["mut"]
    anyC = sorted({c for (_, _, c) in fib})
    # D's fallback on an input with empty fiber: some d must still be output;
    # model "arbitrary" as every d in the alphabet (each gives an event outside S
    # whenever the emitted triple is infeasible).
    Dall = set().union(*fib.values())

    def A(y, z):
        i, pins, mark = rows[y]
        p, block, owner, cmark, _ = cols[z]
        if mark is not None and mark == cmark:
            return mark
        if block is not None and pins.get(block[0]) == block[1]:
            return owner
        return p[i]

    def B(a, w, v):
        match = (w == v) or "B_nomatch" in mut
        if a in primary:
            if match and w is not None and w[0] == "div" and w[1] == a:
                return w[2]
            return h
        if a not in outer:
            (b,) = L[a]
            return b
        if w == v and w is not None and w[0] == "out" and w[1] == a:
            return w[2]
        avoid = {r[2] for r in (w, v) if r is not None and r[0] == "div"}
        opts = [b for b in L[a] if b not in avoid]
        if not opts:
            flags["B_stuck"] = True
            opts = sorted(L[a])
        return memo.pick(("B", a, frozenset(avoid)), opts)

    def C(b, y, w):
        i, pins, mark = rows[y]
        if b == h:
            return i
        if b in pins:
            return pins[b]
        if w is not None and w[0] == "div" and w[2] == b:
            a, c = w[1], w[3]
            if i in grounded:
                chosen = R[a][b]
            else:
                diff = R[a][b] - U[i, b]
                chosen = diff if diff else R[a][b]
            return c if c in chosen else memo.pick(("C", y, b, a), chosen)
        if mark is None or not R[mark][b]:
            flags["C_unreach"] = True
            return anyC[0]
        if w is not None and w[0] == "out" and w[1] == mark and w[2] == b:
            return w[3]
        return memo.pick(("Ct", y, b), R[mark][b])

    def D(b, c, z, v):
        p, block, owner, cmark, _ = cols[z]
        if b == h:
            if c not in p:
                flags["D_unreach"] = True
                return Dall, None
            a = p[c]
        elif block == (b, c):
            a = owner
        elif v is not None and v[0] == "div" and v[2] == b:
            a = v[1]
        elif cmark is not None:
            a = cmark
        else:
            flags["D_unreach"] = True
            return Dall, None
        return fib.get((a, b, c)) or Dall, a

    return A, B, C, D


def run_ge(S, rng, mut=frozenset(), cycle=True, strict=True):
    K = build(S, rng, frozenset(m for m in mut if m != "B_nomatch"), cycle)
    K["mut"] = frozenset(mut)
    memo, flags = Memo(rng), {}
    A, B, C, D = kernels_ge(K, memo, flags)
    gen, n, bad = set(), 0, None
    for y in range(len(K["rows"])):
        for z in range(len(K["cols"])):
            a = A(y, z)
            for w in K["X"]:
                for v in K["X"]:
                    b = B(a, w, v)
                    c = C(b, y, w)
                    ds, dec = D(b, c, z, v)
                    n += 1
                    if strict:
                        check(c in K["R"][a][b], f"Ge infeasible {(a, b, c)}")
                        check(dec == a, f"Ge decode {dec}!={a}")
                    for d in ds:
                        gen.add((a, b, c, d))
    if strict:
        check(not flags, f"Ge flags {flags}")
        check(gen == set(S), "Ge support mismatch")
    return gen == set(S) and not flags, n, K
