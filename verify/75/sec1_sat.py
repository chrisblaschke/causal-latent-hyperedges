"""Audit 75: finite SAT sanity checks for Report 74 Section 1 (independent encoder).

Model: observed A, B, T_1..T_m; arrows A->B, B->T_i, T_i->T_j (i<j); shared root X on {B,T_1..T_m};
A-side roots given as receiver sets. Deterministic functions of finite uniform roots:
  A(all A-roots), B(a, x), T_i(b, t_<i, roots in V_i, x).
A SAT model is a genuine realization (replayed exactly in plain Python below).
UNSAT at bounded sizes is only a sanity check; the theorem is the measure-theoretic proof.
"""
import itertools
import sys
import time

from pysat.solvers import Cadical153

from common import TABLE8, check, table_events


class Enc:
    def __init__(self):
        self.n = 0
        self.cl = []

    def var(self):
        self.n += 1
        return self.n


def solve(events, m, roots, sizes, xsize, outalpha=2):
    """roots: list of receiver index sets (0-based); sizes: list of root sizes."""
    syms = sorted({e[0] for e in events})
    brs = sorted({e[1] for e in events})
    E = Enc()
    V = [[r for r, R in enumerate(roots) if i in R] for i in range(m)]
    check(outalpha == 2, "binary receivers only")
    # A one-hot per root tuple
    rtuples = list(itertools.product(*[range(s) for s in sizes]))
    Av = {rt: {s: E.var() for s in syms} for rt in rtuples}
    for rt in rtuples:
        vs = list(Av[rt].values())
        E.cl.append(vs)
        for p, q in itertools.combinations(vs, 2):
            E.cl.append([-p, -q])
    Bv = {(s, x): {b: E.var() for b in brs} for s in syms for x in range(xsize)}
    for k in Bv:
        vs = list(Bv[k].values())
        E.cl.append(vs)
        for p, q in itertools.combinations(vs, 2):
            E.cl.append([-p, -q])
    Tv = {}

    def T(i, b, pre, rt, x):
        key = (i, b, pre, tuple(rt[r] for r in V[i]), x)
        if key not in Tv:
            Tv[key] = E.var()
        return Tv[key]

    words = list(itertools.product(range(2), repeat=m))
    S = set(events)
    for rt in rtuples:
        for x in range(xsize):
            for s in syms:
                for b in brs:
                    for w in words:
                        lits = [T(i, b, w[:i], rt, x) for i in range(m)]
                        mism = [(-l if w[i] == 1 else l) for i, l in enumerate(lits)]
                        if (s, b, w) not in S:
                            E.cl.append([-Av[rt][s], -Bv[(s, x)][b]] + mism)
    for (s, b, w) in S:
        zs = []
        for rt in rtuples:
            for x in range(xsize):
                z = E.var()
                zs.append(z)
                E.cl.append([-z, Av[rt][s]])
                E.cl.append([-z, Bv[(s, x)][b]])
                for i in range(m):
                    l = T(i, b, w[:i], rt, x)
                    E.cl.append([-z, l if w[i] == 1 else -l])
        E.cl.append(zs)
    with Cadical153(bootstrap_with=E.cl) as sv:
        if not sv.solve():
            return None
        model = set(l for l in sv.get_model() if l > 0)
    fA = {rt: next(s for s in syms if Av[rt][s] in model) for rt in rtuples}
    fB = {k: next(b for b in brs if Bv[k][b] in model) for k in Bv}
    fT = {k: int(v in model) for k, v in Tv.items()}
    return fA, fB, fT, V, rtuples


def replay(sol, m, xsize):
    """Plain-Python replay with parent isolation: T_i sees only (b, prefix, own roots, x)."""
    fA, fB, fT, V, rtuples = sol
    out = set()
    for rt in rtuples:
        for x in range(xsize):
            a = fA[rt]
            b = fB[(a, x)]
            w = ()
            for i in range(m):
                local = tuple(rt[r] for r in V[i])
                w = w + (fT.get((i, b, w, local, x), 0),)
            out.add((a, b, w))
    return out


def main():
    t0 = time.time()
    ev = table_events(TABLE8)
    G13 = [{0}, {1}, {2}]
    print("Full 8-event table in G_1^(3) (singleton roots L_1,L_2,L_3):")
    for sz, xs in [((2, 2, 2), 2), ((3, 3, 3), 2), ((2, 2, 2), 4), ((3, 3, 3), 4), ((4, 4, 4), 3), ((3, 3, 3), 8)]:
        r = solve(ev, 3, G13, list(sz), xs)
        print(f"  roots {sz} |X|={xs}: {'SAT' if r else 'UNSAT'}")
        check(r is None, "8-event table must not be realizable")
    print("Positive controls (two contiguous blocks, Theorem 12):")
    for roots in ([{0}, {1, 2}], [{0, 1}, {2}]):
        found = False
        for sz, xs in [((2, 2), 2), ((3, 3), 2), ((3, 3), 3), ((4, 4), 4)]:
            r = solve(ev, 3, roots, list(sz), xs)
            if r:
                rep = replay(r, 3, xs)
                check(rep == ev, "replay mismatch")
                print(f"  blocks {roots} roots {sz} |X|={xs}: SAT, replay exact")
                found = True
                break
        check(found, "positive control failed")
    print("Positive control: complete reach-2 family G_2^(3):")
    r = solve(ev, 3, [{0, 1}, {0, 2}, {1, 2}], [3, 3, 3], 3)
    check(r is not None and replay(r, 3, 3) == ev, "G_2^(3) control")
    print("  roots (3,3,3) |X|=3: SAT, replay exact")

    print("Single-event deletions in G_1^(3):")
    for e in sorted(ev):
        sub = ev - {e}
        found = None
        for sz, xs in [((2, 2, 2), 2), ((2, 2, 2), 3), ((3, 3, 3), 2), ((3, 3, 3), 3), ((3, 3, 3), 4), ((4, 4, 4), 4)]:
            r = solve(sub, 3, G13, list(sz), xs)
            if r:
                rep = replay(r, 3, xs)
                check(rep == sub, "deletion replay mismatch")
                found = (sz, xs)
                break
        print(f"  delete {e}: {'realizable at roots %s |X|=%d (replay exact)' % found if found else 'NOT FOUND'}")
        check(found is not None, "minimality")

    print("Three disjoint blocks at m=4, table on T1,T2,T3 and T4 := 0:")
    ev4 = {(s, b, w + (0,)) for (s, b, w) in ev}
    for roots in ([{0}, {1}, {2, 3}], [{0}, {1, 3}, {2}], [{0, 3}, {1}, {2}]):
        for sz, xs in [((2, 2, 2), 2), ((3, 3, 3), 3)]:
            r = solve(ev4, 4, roots, list(sz), xs)
            print(f"  blocks {roots} roots {sz} |X|={xs}: {'SAT' if r else 'UNSAT'}")
            check(r is None, "3 blocks must fail")
    # table placed on receivers 1,3,4 of m=4 with T2 constant, singleton roots
    ev4b = {(s, b, (w[0], 0, w[1], w[2])) for (s, b, w) in ev}
    r = solve(ev4b, 4, [{0}, {1}, {2}, {3}], [2, 2, 2, 2], 3)
    print(f"  table on (T1,T3,T4), T2 const, G_1^(4) roots 2^4 |X|=3: {'SAT' if r else 'UNSAT'}")
    check(r is None, "embedding")
    print(f"sec1_sat OK  ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
    sys.exit(0)
