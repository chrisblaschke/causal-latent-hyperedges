"""Audit 73, Section 2: the six-event table at m = 4.

(1) Exact combinatorial check of the four pairs used by the proof: both symbols allow
    branch b, one is forced to b, their b-words first differ at receiver i, and the
    pairs (x,F)@1, (F,y)@2, (y,G)@3, (G,x)@4 exclude every symbol from the box
    P_1(x) x P_2(F) x P_3(y) x P_4(G).
(2) SAT sanity checks (finite deterministic kernels on finite uniform roots; this is a
    special case, so UNSAT is only a consistency check, the proof is the measure argument):
    - pairwise A roots {A,T_i}: expected UNSAT for the six-event table;
    - two block roots {A,T1,T2},{A,T3,T4}: expected SAT (Section 1);
    - deleting any one event: is the pairwise model then SAT? (shows each event matters)
"""
import itertools
import sys
from pysat.solvers import Cadical153
from core import check

TABLE = {("x", 0): "0000", ("y", 1): "0000", ("F", 0): "1000", ("F", 1): "0100",
         ("G", 0): "0001", ("G", 1): "0010"}
SYMS = ["x", "y", "F", "G"]


def combinatorial():
    L = {s: {b for (t, b) in TABLE if t == s} for s in SYMS}
    pairs = [("x", "F", 0, 1), ("F", "y", 1, 2), ("y", "G", 1, 3), ("G", "x", 0, 4)]
    for s, s2, b, i in pairs:
        check(b in L[s] and b in L[s2], "both allow b")
        check(L[s] == {b} or L[s2] == {b}, "one is forced to b")
        w, w2 = TABLE[(s, b)], TABLE[(s2, b)]
        fd = next(k for k in range(4) if w[k] != w2[k]) + 1
        check(fd == i, f"first difference of {s},{s2} on {b} is {fd}, expected {i}")
        check(w[:i - 1] == w2[:i - 1], "common prefix")
        print(f"pair ({s},{s2}) on branch {b}: words {w},{w2}, first differ at T_{i}, prefix '{w[:i-1]}', forced: {[q for q in (s, s2) if L[q] == {b}]}")
    # box exclusion: coordinate i of the box lies in P_i(box_i); symbol s is excluded at
    # coordinate i if P_i(box_i) and P_i(s) are disjoint by a proved pair.
    box = ["x", "F", "y", "G"]
    disjoint = {(1, "x", "F"), (2, "F", "y"), (3, "y", "G"), (4, "G", "x")}
    disjoint |= {(i, b, a) for (i, a, b) in disjoint}
    for s in SYMS:
        ex = [i for i in range(1, 5) if (i, box[i - 1], s) in disjoint]
        check(ex, f"symbol {s} not excluded")
        print(f"symbol {s} excluded by coordinate(s) {ex}")


class Enc:
    def __init__(self):
        self.n = 0
        self.cl = []
        self.names = {}

    def var(self, key):
        if key not in self.names:
            self.n += 1
            self.names[key] = self.n
        return self.names[key]

    def onehot(self, key, vals):
        vs = [self.var(key + (v,)) for v in vals]
        self.cl.append(vs)
        for a, b in itertools.combinations(vs, 2):
            self.cl.append([-a, -b])
        return vs


def sat_model(table, roots, nR, nX, m=4):
    """roots: list of receiver index sets (1-based) for A-incident roots.
    A(r), B(a,x), T_i(b, prefix, r restricted to roots hitting T_i, x). Deterministic."""
    syms = sorted({s for (s, b) in table})
    allowed = {}
    for (s, b), w in table.items():
        allowed.setdefault((s, b), set()).add(tuple(int(ch) for ch in w))
    e = Enc()
    rvals = list(itertools.product(range(nR), repeat=len(roots)))
    for r in rvals:
        e.onehot(("A", r), syms)
    for s in syms:
        for x in range(nX):
            e.onehot(("B", s, x), [0, 1])
    seen = {i: [q for q, inc in enumerate(roots) if i in inc] for i in range(1, m + 1)}
    for i in range(1, m + 1):
        for b in (0, 1):
            for pre in itertools.product((0, 1), repeat=i - 1):
                for rs in itertools.product(range(nR), repeat=len(seen[i])):
                    for x in range(nX):
                        e.var(("T", i, b, pre, rs, x))  # true = output 1
    events = sorted(table)
    cover = {ev: [] for ev in events}
    for r in rvals:
        for x in range(nX):
            for s in syms:
                for b in (0, 1):
                    A_ = e.var(("A", r, s))
                    B_ = e.var(("B", s, x, b))
                    for word in itertools.product((0, 1), repeat=m):
                        lits = [-A_, -B_]
                        for i in range(1, m + 1):
                            rs = tuple(r[q] for q in seen[i])
                            t = e.var(("T", i, b, word[:i - 1], rs, x))
                            lits.append(-t if word[i - 1] else t)
                        if word not in allowed.get((s, b), set()):
                            e.cl.append(lits)
                        else:
                            # aux: this tuple realizes event (s,b) with this word
                            aux = e.var(("cov", s, b, word, r, x))
                            e.cl.append([-aux, A_])
                            e.cl.append([-aux, B_])
                            for lit in lits[2:]:
                                e.cl.append([-aux, -lit])
                            cover[(s, b, word)] = cover.get((s, b, word), []) + [aux]
    for (s, b), ws in allowed.items():
        for w in ws:
            e.cl.append(cover[(s, b, w)])
    with Cadical153(bootstrap_with=e.cl) as solver:
        return solver.solve()


def main():
    combinatorial()
    pair = [{1}, {2}, {3}, {4}]
    block = [{1, 2}, {3, 4}]
    for (nR, nX) in [(2, 2), (3, 2), (2, 4), (3, 3), (4, 2)]:
        r1 = sat_model(TABLE, pair, nR, nX)
        check(not r1, "pairwise model unexpectedly SAT")
        print(f"pairwise roots, |L_i|={nR}, |X|={nX}: UNSAT (as the proof predicts)", flush=True)
    for (nR, nX) in [(2, 2), (2, 3), (3, 3), (4, 4)]:
        r2 = sat_model(TABLE, block, nR, nX)
        print(f"block roots {{A,T1,T2}},{{A,T3,T4}}, |root|={nR}, |X|={nX}: {'SAT' if r2 else 'UNSAT'}", flush=True)
        if r2:
            break
    # delete one event at a time
    for ev in sorted(TABLE):
        t2 = {k: v for k, v in TABLE.items() if k != ev}
        res = sat_model(t2, pair, 3, 3)
        print(f"pairwise roots, table minus {ev}: {'SAT' if res else 'UNSAT'} at sizes (3,3)", flush=True)


if __name__ == "__main__":
    main()
