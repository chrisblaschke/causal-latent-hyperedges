"""Audit 73: independent re-implementation of Manuscript 1 Theorem 10 (G_g) and its
G_e split-request version, with the Report 66 Section 3 extensions (reserved columns,
deterministic-tag column case and row case). Written from the prose of Manuscript 1
section 9 and Report 66 section 3 only; scratch/66 was NOT opened while writing this.

Every observed kernel is a closure receiving only its parents' values. Every free
choice of the proof (h tie-break, injections, owners, fillers, i0, bad pin, fallbacks)
is drawn at random and memoized so that each kernel is a function.
"""
import itertools
import random


class CheckError(Exception):
    pass


def check(cond, msg="check failed"):
    if not cond:
        raise CheckError(msg)


ERR = ("ERR",)  # value returned on a branch the proof calls unreachable


class Memo:
    """Adversarial but fixed choice: first call with a key picks at random."""

    def __init__(self, rng):
        self.rng = rng
        self.d = {}

    def pick(self, key, options):
        options = sorted(options, key=repr)
        check(len(options) > 0, f"empty option set at {key}")
        if key not in self.d:
            self.d[key] = self.rng.choice(options)
        v = self.d[key]
        check(v in options, "memo inconsistency")
        return v


def analyse(S):
    R, fib = {}, {}
    for (a, b, c, d) in S:
        R.setdefault(a, {}).setdefault(b, set()).add(c)
        fib.setdefault((a, b, c), set()).add(d)
    L = {a: set(R[a]) for a in R}
    return R, L, fib


class Construction:
    """mode: 'gg' or 'ge'. outer_rules: dict t -> 'old' | 'resv' | 'col' | 'row'
    (only used for 'ge'; for 'gg' every outer uses the G_g rule).
    det: deterministic-tag flag (needed by 'col'/'row').
    mut: set of mutation names."""

    def __init__(self, S, rng, mode="gg", rows_mode="product", h=None,
                 outer_rules=None, mut=frozenset(), row_case_index=None,
                 row_case_row=None, resv_fillers=None):
        self.S = set(S)
        self.rng = rng
        self.mode = mode
        self.mut = set(mut)
        self.memo = Memo(rng)
        R, L, fib = analyse(S)
        self.R, self.L, self.fib = R, L, fib
        self.Avals = sorted(R, key=repr)
        self.Bvals = sorted({b for a in R for b in L[a]}, key=repr)
        self.anchors = {a for a in R if len(L[a]) == 1}
        G = {b: set() for b in self.Bvals}
        for a in self.anchors:
            (b,) = tuple(L[a])
            G[b] |= R[a][b]
        self.G = G
        best = max(len(G[b]) for b in self.Bvals)
        if h is None:
            h = rng.choice([b for b in self.Bvals if len(G[b]) == best])
        check(len(G[h]) == best, "h not maximal")
        self.h = h
        self.primary = {a for a in R if h in L[a]}
        self.outer = {a for a in R if len(L[a]) >= 2 and h not in L[a]}
        self.nonprim_anchor = {a for a in self.anchors if L[a] != {h}}
        self.flex_primary = {a for a in self.primary if len(L[a]) >= 2}
        self.I = sorted(set().union(*[R[a][h] for a in self.primary]), key=repr)
        self.Q = {i: {a for a in self.primary if i in R[a][h]} for i in self.I}
        self.grounded = {i for i in self.I if i in G[h]}
        # injections and pin maps
        self.P = {i: {} for i in self.I}
        for b in self.Bvals:
            if b == h:
                continue
            tgt = sorted(G[h], key=repr)
            rng.shuffle(tgt)
            for idx, j in enumerate(sorted(G[b], key=repr)):
                self.P[tgt[idx]][b] = j
        # U sets and state lists at ungrounded indices
        self.U, self.wild = {}, {}
        for i in self.I:
            if i in self.grounded:
                continue
            for b in self.Bvals:
                if b == h:
                    continue
                inter = set(G[b])
                for a in self.Q[i]:
                    inter &= R[a].get(b, set())
                self.U[(i, b)] = inter
                w = (not inter) or any(R[a].get(b, set()) - inter for a in self.Q[i])
                self.wild[(i, b)] = w
        self.offh = [b for b in self.Bvals if b != h]
        # outer rules
        self.outer_rules = dict(outer_rules or {})
        for t in self.outer:
            self.outer_rules.setdefault(t, "old" if mode == "ge" else "gg")
        self.row_case_index = row_case_index or {}
        self.resv_fillers = resv_fillers or {}
        self.build_rows(rows_mode, row_case_row or {})
        self.build_cols()
        self.build_requests()

    # ---------- helpers ----------
    def Rf(self, a, b):
        return self.R[a].get(b, set())

    def f(self, a, b):  # deterministic tag
        s = self.Rf(a, b)
        check(len(s) == 1, "f on non-deterministic or unavailable tag")
        return next(iter(s))

    def state_list(self, i, b):
        st = [("pin", j) for j in sorted(self.U[(i, b)], key=repr)]
        if self.wild[(i, b)]:
            st.append(("wild",))
        check(len(st) > 0, "empty state list")
        return st

    # ---------- rows ----------
    def build_rows(self, rows_mode, row_case_row):
        rows = []
        h = self.h
        self.ordinary_rows_at = {}
        for i in self.I:
            if i in self.grounded:
                rows.append({"i": i, "pins": {}, "mark": None, "kind": "plain"})
                if self.P[i]:
                    rows.append({"i": i, "pins": dict(self.P[i]), "mark": None, "kind": "prot"})
            else:
                lists = [self.state_list(i, b) for b in self.offh]
                if rows_mode == "product":
                    combos = list(itertools.product(*lists))
                else:
                    n = max([len(x) for x in lists] + [1])
                    combos = [tuple(lst[r % len(lst)] for lst in lists) for r in range(n)]
                for combo in combos:
                    pins = {b: st[1] for b, st in zip(self.offh, combo) if st[0] == "pin"}
                    rows.append({"i": i, "pins": pins, "mark": None, "kind": "ung"})
        ordinary = list(rows)
        if self.grounded:
            i0 = self.rng.choice(sorted(self.grounded, key=repr))
        else:
            i0 = self.rng.choice(self.I)
        if "i0_ungrounded" in self.mut:
            ung = [i for i in self.I if i not in self.grounded]
            if ung:
                i0 = self.rng.choice(ung)
        self.i0 = i0
        for t in sorted(self.outer, key=repr):
            rule = self.outer_rules[t]
            if rule == "pure":
                i = self.row_case_index[t]
                check(i in self.grounded and all(self.L[a] == {self.h} for a in self.Q[i]), "pure index")
                rows.append({"i": i, "pins": {}, "mark": t, "kind": "pure"})
            elif rule == "row":
                i = self.row_case_index[t]
                cands = [r for r in ordinary if r["i"] == i]
                if "row_pick_protected" in self.mut and any(r["kind"] == "prot" for r in cands):
                    cands = [r for r in cands if r["kind"] == "prot"]
                if "row_pick_plain" in self.mut and any(r["kind"] == "plain" for r in cands):
                    cands = [r for r in cands if r["kind"] == "plain"]
                if t in row_case_row:
                    base = row_case_row[t]
                else:
                    base = self.rng.choice(cands)
                pins = dict(base["pins"])
                if "row_drop_pins" in self.mut:
                    pins = {}
                rows.append({"i": i, "pins": pins, "mark": t, "kind": "rowcase"})
            else:
                rows.append({"i": i0, "pins": {}, "mark": t, "kind": "marked"})
        self.rows = rows

    # ---------- columns ----------
    def filler(self, i, block, key):
        h = self.h
        Qi = sorted(self.Q[i], key=repr)
        if i in self.grounded:
            return self.memo.pick(("fill", key, i), [a for a in Qi if self.L[a] == {h}])
        if block is None:
            return self.memo.pick(("fill", key, i), Qi)
        if "free_blocked_filler" in self.mut:
            return self.memo.pick(("fill", key, i), Qi)
        b, j = block
        if j not in self.U[(i, b)]:
            return self.memo.pick(("fill", key, i), [a for a in Qi if j not in self.Rf(a, b)])
        if self.wild[(i, b)]:
            return self.memo.pick(("fill", key, i), [a for a in Qi if self.Rf(a, b) - self.U[(i, b)]])
        return self.memo.pick(("fill", key, i), Qi)

    def owner(self, b, j, key):
        return self.memo.pick(("own", key), [o for o in self.anchors if self.L[o] == {b} and j in self.R[o][b]])

    def build_cols(self):
        cols = []
        h = self.h
        for i in self.I:
            for a in sorted(self.Q[i], key=repr):
                key = ("tgt", i, a)
                block, own = None, None
                if i in self.grounded and "no_bad_pin_block" not in self.mut:
                    bad = [(b, j) for b, j in self.P[i].items() if b in self.L[a] and j not in self.Rf(a, b)]
                    if bad:
                        block = self.memo.pick(("bad", key), bad)
                        own = self.owner(block[0], block[1], key)
                p = {k: (a if k == i else self.filler(k, block, key)) for k in self.I}
                cols.append({"p": p, "block": block, "owner": own, "mark": None, "kind": "tgt", "target": (i, a)})
        for a in sorted(self.nonprim_anchor, key=repr):
            (b,) = tuple(self.L[a])
            for j in sorted(self.R[a][b], key=repr):
                key = ("anc", a, b, j)
                block = (b, j)
                p = {k: self.filler(k, block, key) for k in self.I}
                cols.append({"p": p, "block": block, "owner": a, "mark": None, "kind": "anc", "target": None})
        for t in sorted(self.outer, key=repr):
            key = ("out", t)
            rule = self.outer_rules[t]
            p = {}
            for k in self.I:
                if rule in ("resv", "col") and k not in self.grounded:
                    p[k] = self.memo.pick(("fill", key, k), self.resv_fillers[t][k])
                elif rule in ("resv", "col") and "resv_grounded_flexible" in self.mut and \
                        [a for a in self.Q[k] if len(self.L[a]) >= 2 and not (self.L[a] & self.L[t])]:
                    p[k] = self.memo.pick(("fill", key, k), [a for a in self.Q[k] if len(self.L[a]) >= 2 and not (self.L[a] & self.L[t])])
                else:
                    p[k] = self.filler(k, None, key)
            cols.append({"p": p, "block": None, "owner": None, "mark": t, "kind": "outer", "target": None, "rule": rule})
        self.cols = cols

    # ---------- requests ----------
    def build_requests(self):
        X = [("none",)]
        for a in sorted(self.flex_primary, key=repr):
            for b in self.offh:
                for c in sorted(self.Rf(a, b), key=repr):
                    X.append(("div", a, b, c))
        for t in sorted(self.outer, key=repr):
            for b in sorted(self.L[t], key=repr):
                for c in sorted(self.R[t][b], key=repr):
                    X.append(("out", t, b, c))
        self.X = X

    @staticmethod
    def divb(x):
        return x[2] if x[0] == "div" else None

    # ---------- kernels (parent-isolated) ----------
    def kA(self, y, z):
        row, col = self.rows[y], self.cols[z]
        if row["mark"] is not None and col["mark"] == row["mark"] and "ignore_marks" not in self.mut:
            return row["mark"]
        if col["block"] is not None and "no_owner" not in self.mut:
            b, j = col["block"]
            if row["pins"].get(b) == j:
                return col["owner"]
        return col["p"][row["i"]]

    def kB_gg(self, a, x):
        h = self.h
        if a in self.primary:
            if x[0] == "div" and x[1] == a:
                return x[2]
            return h
        if a in self.anchors:
            return next(iter(self.L[a]))
        # outer
        if x[0] == "out" and x[1] == a:
            return x[2]
        avoid = {self.divb(x)}
        if "outer_no_avoid" in self.mut:
            avoid = set()
        return self.memo.pick(("Bout", a, x), [b for b in self.L[a] if b not in avoid])

    def kB_ge(self, a, w, v):
        h = self.h
        if a in self.primary:
            if (w == v or "divert_on_w" in self.mut) and w[0] == "div" and w[1] == a:
                return w[2]
            return h
        if a in self.anchors:
            return next(iter(self.L[a]))
        if w == v and w[0] == "out" and w[1] == a:
            return w[2]
        rule = self.outer_rules[a]
        if rule == "old":
            avoid = {self.divb(w), self.divb(v)}
        elif rule in ("resv", "col"):
            avoid = {self.divb(w)}
            if "col_avoid_v_not_w" in self.mut:
                avoid = {self.divb(v)}
        elif rule in ("row", "pure"):
            avoid = {self.divb(v)}
            if "row_avoid_w_not_v" in self.mut:
                avoid = {self.divb(w)}
        else:
            raise CheckError("bad rule")
        opts = [b for b in self.L[a] if b not in avoid]
        if not opts:
            return ERR  # stuck: B cannot avoid both
        return self.memo.pick(("Bout", a, w, v), opts)

    def kC(self, b, y, x):
        """C(B, Y, request) ; x is X (gg) or W (ge)."""
        if b == ERR:
            return ERR
        row = self.rows[y]
        h = self.h
        if b == self.h:
            return row["i"]
        if row["kind"] == "rowcase" and "row_no_override" not in self.mut:
            t = row["mark"]
            if b in self.L[t]:
                return self.f(t, b)
        if row["kind"] == "pure" and "pure_no_override" not in self.mut:
            t = row["mark"]
            if b not in self.L[t]:
                return ERR
            if x[0] == "out" and x[1] == t and x[2] == b:
                return x[3]
            return self.memo.pick(("Cpure", b, y, x), self.R[t][b])
        if b in row["pins"]:
            return row["pins"][b]
        if x[0] == "div" and x[2] == b:
            a = x[1]
            i = row["i"]
            allowed = set(self.Rf(a, b))
            if i not in self.grounded and "no_prefer_outside_U" not in self.mut:
                diff = allowed - self.U[(i, b)]
                if diff:
                    allowed = diff
            if not allowed:
                return ERR
            if x[3] in allowed:
                return x[3]
            return self.memo.pick(("Cfb", b, y, x), allowed)
        t = row["mark"]
        if t is None or b not in self.L[t]:
            return ERR
        if x[0] == "out" and x[1] == t and x[2] == b:
            return x[3]
        return self.memo.pick(("Cmk", b, y, x), self.R[t][b])

    def kdec(self, b, c, z, x):
        """dec(B, C, Z, request) ; x is X (gg) or V (ge)."""
        if b == ERR or c == ERR:
            return ERR
        col = self.cols[z]
        if b == self.h:
            return col["p"].get(c, ERR)
        if col["block"] == (b, c) and "dec_skip_block" not in self.mut:
            return col["owner"]
        if self.mode == "ge" and col["mark"] is not None and "no_priority" not in self.mut:
            t, rule = col["mark"], col["rule"]
            if rule == "resv" and b in self.L[t]:
                return t
            if rule == "col" and b in self.L[t] and c == self.f(t, b):
                return t
        if x[0] == "div" and x[2] == b:
            return x[1]
        if col["mark"] is None:
            return ERR
        return col["mark"]


def verify_gg(con, collect=True):
    """Enumerate every (y,z,x). Return (ok, generated_support, nerr, ntuples)."""
    S = con.S
    gen = set()
    nerr = 0
    n = 0
    Dall = sorted({d for (_, _, _, d) in S}, key=repr)
    for y in range(len(con.rows)):
        for z in range(len(con.cols)):
            a = con.kA(y, z)
            for x in con.X:
                n += 1
                b = con.kB_gg(a, x)
                c = con.kC(b, y, x)
                dd = con.kdec(b, c, z, x)
                if (a, b, c) not in con.fib or dd != a:
                    nerr += 1
                fiber = con.fib.get((dd, b, c))
                if fiber is None:
                    fiber = Dall
                for d in fiber:
                    gen.add((a, b, c, d))
    return (nerr == 0 and gen == S), gen, nerr, n


def verify_ge(con):
    S = con.S
    gen = set()
    nerr = 0
    n = 0
    Dall = sorted({d for (_, _, _, d) in S}, key=repr)
    X = con.X
    for y in range(len(con.rows)):
        for z in range(len(con.cols)):
            a = con.kA(y, z)
            for w in X:
                for v in X:
                    n += 1
                    b = con.kB_ge(a, w, v)
                    c = con.kC(b, y, w)
                    dd = con.kdec(b, c, z, v)
                    if (a, b, c) not in con.fib or dd != a:
                        nerr += 1
                        gen.add(("BAD", a, b, c, dd))
                        continue
                    for d in con.fib[(dd, b, c)]:
                        gen.add((a, b, c, d))
    return (nerr == 0 and gen == S), gen, nerr, n


# ---------- Section 3 classification ----------
def divertible_branches(con):
    out = set()
    for a in con.flex_primary:
        out |= set(con.L[a]) - {con.h}
    return out


def problematic(con):
    db = divertible_branches(con)
    return sorted([t for t in con.outer if len(con.L[t]) == 2 and con.L[t] <= db], key=repr)


def old_ok(con, t):
    db = divertible_branches(con)
    return len(con.L[t]) >= 3 or bool(con.L[t] - db)
