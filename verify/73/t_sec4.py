"""Audit 73, Section 4: the eight-symbol deterministic-tag example with D = A.

(1) At every eligible pivot h, some problematic two-branch outer t defeats the
    reserved-column test, the deterministic column test, and the row test at every
    index (ungrounded rows, and plain rows at grounded indices).
(2) Independent SAT search (my own encoding, PySAT) for an explicit G_e table
    A(y,z), B(a,w,v), C(b,y,w), D(b,c,z,v) with D = A, then a plain-Python replay over
    every root tuple.
"""
import itertools
import random
from pysat.solvers import Cadical153
from core import Construction, problematic, old_ok, check

PROFILES = ["0--", "-0-", "--0", "00-", "0-1", "-00", "101", "010"]
S = set()
for a, prof in enumerate(PROFILES):
    for b, ch in enumerate(prof):
        if ch != "-":
            S.add((a, b, int(ch), a))  # D = A
F = {(a, b): c for (a, b, c, d) in S}
L = {a: {b for (x, b) in F if x == a} for a in range(8)}


def tests():
    for h in range(3):
        con = Construction(S, random.Random(h), mode="gg", h=h)
        probs = problematic(con)
        ung = [i for i in con.I if i not in con.grounded]
        print(f"pivot h={h}: |G_b|={[len(con.G[b]) for b in range(3)]}, primaries={sorted(con.primary)}, "
              f"outers={sorted(con.outer)}, problematic={probs}, ungrounded={ung}, Q={ {i: sorted(con.Q[i]) for i in con.I} }")
        defeated = []
        for t in probs:
            resv = all(any(not (con.L[p] & con.L[t]) for p in con.Q[i]) for i in ung)
            colok = all(any(all(F[(a, b)] != F[(t, b)] for b in con.L[a] & con.L[t]) for a in con.Q[i]) for i in ung)
            rows_any = [i for i in con.I if all(F[(a, b)] == F[(t, b)] for a in con.Q[i] for b in con.L[a] & con.L[t])]
            deg = all(len(con.L[a] & con.L[t]) <= 1 for a in con.primary)
            print(f"   t={t} L_t={sorted(con.L[t])}: old rule ok={old_ok(con, t)}, reserved(disjoint)={resv}, "
                  f"column={colok}, row index (any i)={rows_any}, degree hyp={deg}")
            if not (resv or colok or rows_any):
                defeated.append(t)
        check(defeated, f"pivot {h}: no outer defeats all tests")
        print(f"   -> defeated by every Section 3 test: {defeated}")


def sat_search(nY, nZ, nW, nV):
    n = 0
    names = {}
    cl = []

    def var(k):
        nonlocal n
        if k not in names:
            n += 1
            names[k] = n
        return names[k]

    def onehot(keys):
        vs = [var(k) for k in keys]
        cl.append(vs)
        for p, q in itertools.combinations(vs, 2):
            cl.append([-p, -q])

    A_, B_ = range(8), range(3)
    for y in range(nY):
        for z in range(nZ):
            onehot([("A", y, z, a) for a in A_])
    for a in A_:
        for w in range(nW):
            for v in range(nV):
                onehot([("B", a, w, v, b) for b in sorted(L[a])])
    for b in B_:
        for y in range(nY):
            for w in range(nW):
                onehot([("C", b, y, w, c) for c in (0, 1)])
        for c in (0, 1):
            for z in range(nZ):
                for v in range(nV):
                    onehot([("D", b, c, z, v, a) for a in A_])
    cover = {(a, b): [] for (a, b) in F}
    for y, z, w, v in itertools.product(range(nY), range(nZ), range(nW), range(nV)):
        for a in A_:
            for b in L[a]:
                pre = [-var(("A", y, z, a)), -var(("B", a, w, v, b))]
                c = F[(a, b)]
                cl.append(pre + [var(("C", b, y, w, c))])
                cl.append(pre + [var(("D", b, c, z, v, a))])
                aux = var(("cov", a, b, y, z, w, v))
                cl.append([-aux, var(("A", y, z, a))])
                cl.append([-aux, var(("B", a, w, v, b))])
                cover[(a, b)].append(aux)
    for k, lst in cover.items():
        cl.append(lst)
    with Cadical153(bootstrap_with=cl) as s:
        if not s.solve():
            return None
        model = set(x for x in s.get_model() if x > 0)
    inv = {v: k for k, v in names.items()}
    tab = {}
    for x in model:
        k = inv[x]
        if k[0] in ("A", "B", "C", "D"):
            tab[k[:-1]] = k[-1]
    return tab


def replay(tab, nY, nZ, nW, nV):
    def A(y, z): return tab[("A", y, z)]
    def B(a, w, v): return tab[("B", a, w, v)]
    def C(b, y, w): return tab[("C", b, y, w)]
    def D(b, c, z, v): return tab[("D", b, c, z, v)]
    gen = set()
    for y, z, w, v in itertools.product(range(nY), range(nZ), range(nW), range(nV)):
        a = A(y, z); b = B(a, w, v); c = C(b, y, w); d = D(b, c, z, v)
        gen.add((a, b, c, d))
    return gen


def main():
    tests()
    for sz in [(2, 2, 2, 2), (3, 3, 2, 2), (3, 3, 3, 3), (4, 4, 3, 3), (4, 4, 4, 4), (5, 5, 4, 4), (6, 6, 4, 4)]:
        tab = sat_search(*sz)
        print(f"SAT search sizes (Y,Z,W,V)={sz}: {'found' if tab else 'none'}", flush=True)
        if tab:
            gen = replay(tab, *sz)
            check(gen == S, "replay mismatch")
            print(f"replay over all {sz[0]*sz[1]*sz[2]*sz[3]} root tuples: generated support == S ({len(S)} events), D == A everywhere")
            Atab = [[tab[("A", y, z)] for z in range(sz[1])] for y in range(sz[0])]
            print("A(y,z) table:", Atab)
            break


if __name__ == "__main__":
    main()
