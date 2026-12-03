"""Audit 62: support constructions rebuilt from the proof text of Report 60.
Theorem 5 (common-h supports in G_e, all H supports), binary-A support lemma (G_a and G_c),
Theorem 9 (every support with <=3 positive A symbols in G_e, all case branches).
Supports are computed exactly by enumerating every root value with set-valued kernels.
"""
import random
from itertools import product, permutations
from engine import check, support

NULL = "null"


def fibers(S):
    L, Fb = {}, {}
    for (a, b, c, d) in S:
        L.setdefault(a, set()).add(b)
        Fb.setdefault((a, b), set()).add((c, d))
    return L, Fb


def one_branch(slice_events):
    """slice_events: set of (a,c,d). Returns (Ylist, Zlist, KA, Ccode, Dfun) for a one-branch support model:
    Y = c, Z = table c -> a, A = Z[Y], C = Y, D in {d : (a,c,d) in slice}."""
    Cs = sorted({c for (_, c, _) in slice_events})
    opts = [sorted({a for (a, c2, _) in slice_events if c2 == c}, key=str) for c in Cs]
    Zs = [dict(zip(Cs, combo)) for combo in product(*opts)]
    dset = {}
    for (a, c, d) in slice_events:
        dset.setdefault((a, c), set()).add(d)
    return Cs, Zs, dset


# ---------- Theorem 5 ----------
def thm5_model(S):
    L, Fb = fibers(S)
    As = sorted(L)
    common = [h for h in set.intersection(*[L[a] for a in As])]
    check(common, "no common h")
    h = sorted(common)[0]
    base = {(a, c, d) for (a, b, c, d) in S if b == h}
    Cs, Zs, dset = one_branch(base)
    off = sorted(e for e in S if e[1] != h)
    labels = [NULL] + off
    roots = {"Y": Cs, "Z": Zs, "W": labels, "V": labels}

    def KA(y, z):
        return {z[y]}

    def KB(a, w, v):
        if w != NULL and w == v and w[0] == a:
            return {w[1]}
        return {h}

    def KC(b, y, w):
        return {y} if b == h else {w[2]}

    def KD(b, c, z, v):
        if b == h:
            return dset[(z[c], c)]
        return {v[3]}

    return roots, KA, KB, KC, KD


# ---------- binary-A support lemma (G_a and G_c) ----------
def binA_model(S, graph):
    L, Fb = fibers(S)
    As = sorted(L)
    check(len(As) <= 2, "binary A")
    csets, dsets = {}, {}
    for (a, b, c, d) in S:
        csets.setdefault((a, b), set()).add(c)
        dsets.setdefault((a, b, c), set()).add(d)
    if len(As) == 1:
        a0 = As[0]
        if graph == "G_a":
            roots = {"Y": [0], "Z": [0], "W": [0]}
            return roots, (lambda y, z: {a0}), (lambda a, w: L[a0]), (lambda b, y, w: csets[(a0, b)]), (lambda b, c, z: dsets[(a0, b, c)])
        roots = {"Y": [0], "Z": [0], "V": [0]}
        return roots, (lambda y, z: {a0}), (lambda a, v: L[a0]), (lambda b, y: csets[(a0, b)]), (lambda b, c, z, v: dsets[(a0, b, c)])
    a0, a1 = As
    if len(L[a0]) >= 2 and len(L[a1]) >= 2:
        plans = [(x, y) for x in sorted(L[a0]) for y in sorted(L[a1]) if x != y]
        idx = {a0: 0, a1: 1}
        if graph == "G_a":  # A in AD (Z), plan at BC (W)
            roots = {"Y": [0], "Z": [a0, a1], "W": plans}
            KA = lambda y, z: {z}
            KB = lambda a, w: {w[idx[a]]}
            KC = lambda b, y, w: csets[(a0 if w[0] == b else a1, b)]
            KD = lambda b, c, z: dsets[(z, b, c)]
        else:  # A in AC (Y), plan at BD (V)
            roots = {"Y": [a0, a1], "Z": [0], "V": plans}
            KA = lambda y, z: {y}
            KB = lambda a, v: {v[idx[a]]}
            KC = lambda b, y: csets[(y, b)]
            KD = lambda b, c, z, v: dsets[(a0 if v[0] == b else a1, b, c)]
        return roots, KA, KB, KC, KD
    # one symbol (call it s0) has a single B value h
    s0, s1 = (a0, a1) if len(L[a0]) == 1 else (a1, a0)
    h = next(iter(L[s0]))
    if h not in L[s1]:
        # B identifies A
        who = {b: (s0 if b == h else s1) for b in L[s0] | L[s1]}
        if graph == "G_a":
            roots = {"Y": [0], "Z": [s0, s1], "W": [0]}
            return roots, (lambda y, z: {z}), (lambda a, w: L[a]), (lambda b, y, w: csets[(who[b], b)]), (lambda b, c, z: dsets[(who[b], b, c)])
        roots = {"Y": [s0, s1], "Z": [0], "V": [0]}
        return roots, (lambda y, z: {y}), (lambda a, v: L[a]), (lambda b, y: csets[(who[b], b)]), (lambda b, c, z, v: dsets[(who[b], b, c)])
    base = {(a, c, d) for (a, b, c, d) in S if b == h}
    Cs, Zs, dset = one_branch(base)
    # one-branch uses AC (Y) and AD (Z) and C->D in both graphs
    KA = lambda y, z: {z[y]}

    def Bset(a):
        return {h} if a == s0 else L[s1]

    def Cset(b, y):
        return {y} if b == h else csets[(s1, b)]

    def Dset(b, c, z):
        return dset[(z[c], c)] if b == h else dsets[(s1, b, c)]

    if graph == "G_a":
        roots = {"Y": Cs, "Z": Zs, "W": [0]}
        return roots, KA, (lambda a, w: Bset(a)), (lambda b, y, w: Cset(b, y)), (lambda b, c, z: Dset(b, c, z))
    roots = {"Y": Cs, "Z": Zs, "V": [0]}
    return roots, KA, (lambda a, v: Bset(a)), (lambda b, y: Cset(b, y)), (lambda b, c, z, v: Dset(b, c, z))


# ---------- Theorem 9 (G_e) ----------
def thm9_model(S):
    L, Fb = fibers(S)
    As = sorted(L)
    if len(As) <= 2:
        roots, KA, KB, KC, KD = binA_model(S, "G_c")  # G_c is a subgraph of G_e: add a trivial W
        return ({"Y": roots["Y"], "Z": roots["Z"], "W": [0], "V": roots["V"]}, KA,
                (lambda a, w, v: KB(a, v)), (lambda b, y, w: KC(b, y)), (lambda b, c, z, v: KD(b, c, z, v)), "binary-A lemma")
    check(len(As) == 3, "ternary")
    if set.intersection(*[L[a] for a in As]):
        return thm5_model(S) + ("common h (Thm 5)",)
    csets, dsets = {}, {}
    for (a, b, c, d) in S:
        csets.setdefault((a, b), set()).add(c)
        dsets.setdefault((a, b, c), set()).add(d)
    singles = [a for a in As if len(L[a]) == 1]
    if not singles:
        plans = [p for p in product(*[sorted(L[a]) for a in As]) if len(set(p)) == 3]
        roots = {"Y": As, "Z": [0], "W": [0], "V": plans}
        KA = lambda y, z: {y}
        KB = lambda a, w, v: {v[As.index(a)]}
        KC = lambda b, y, w: csets[(y, b)]
        KD = lambda b, c, z, v: dsets[(As[v.index(b)], b, c)]
        return roots, KA, KB, KC, KD, "no singleton: injective plans"
    if len(singles) == 1:
        s0 = singles[0]
        h = next(iter(L[s0]))
        rest = [a for a in As if a != s0]
        allow = [a for a in rest if h in L[a]]
        if not allow:
            s1, s2 = rest
            plans = [(x, y) for x in sorted(L[s1]) for y in sorted(L[s2]) if x != y]
            roots = {"Y": As, "Z": [0], "W": [0], "V": plans}
            KA = lambda y, z: {y}
            KB = lambda a, w, v: {h} if a == s0 else {v[0] if a == s1 else v[1]}
            KC = lambda b, y, w: csets[(y, b)]
            KD = lambda b, c, z, v: dsets[((s0 if b == h else (s1 if v[0] == b else s2)), b, c)]
            return roots, KA, KB, KC, KD, "one singleton, h private"
        check(len(allow) == 1, "both allow h would be common h")
        s1 = allow[0]
        s2 = [a for a in rest if a != s1][0]
        base = {(a, c, d) for (a, b, c, d) in S if b == h}
        check({a for (a, _, _) in base} == {s0, s1}, "baseline symbols")
        Cs, Zs, dset = one_branch(base)
        Ys = [("2", None)] + [("n", c) for c in Cs]
        plans = [(x, y) for x in sorted(L[s1]) for y in sorted(L[s2]) if x != y]
        roots = {"Y": Ys, "Z": Zs, "W": [0], "V": plans}

        def KA(y, z):
            return {s2} if y[0] == "2" else {z[y[1]]}

        def KB(a, w, v):
            return {h} if a == s0 else ({v[0]} if a == s1 else {v[1]})

        def KC(b, y, w):
            if b == h:
                check(y[0] == "n", "h reached from group 2")
                return {y[1]}
            return csets[((s2 if y[0] == "2" else s1), b)]

        def KD(b, c, z, v):
            if b == h:
                return dset[(z[c], c)]
            return dsets[((s1 if v[0] == b else s2), b, c)]

        return roots, KA, KB, KC, KD, "one singleton, one other allows h"
    # >=2 singletons, at most one flexible
    flex = [a for a in As if len(L[a]) >= 2]
    anchor_b = {a: next(iter(L[a])) for a in As if len(L[a]) == 1}
    Bvals = sorted(set().union(*L.values()))
    if not flex:
        groups = {}
        for a, b in anchor_b.items():
            groups.setdefault(b, set())
        blocks = {}
        for b in groups:
            blocks[b] = one_branch({(a, c, d) for (a, bb, c, d) in S if bb == b})
        Ys = [(b, c) for b in sorted(blocks) for c in blocks[b][0]]
        Zkeys = sorted(blocks)
        Zs = [dict(zip(Zkeys, combo)) for combo in product(*[blocks[b][1] for b in Zkeys])]
        roots = {"Y": Ys, "Z": Zs, "W": [0], "V": [0]}
        KA = lambda y, z: {z[y[0]][y[1]]}
        KB = lambda a, w, v: {anchor_b[a]}
        KC = lambda b, y, w: {y[1]}
        KD = lambda b, c, z, v: blocks[b][2][(z[b][c], c)]
        return roots, KA, KB, KC, KD, "all singletons: grouped one-branch"
    Fs = flex[0]
    blocks = {}
    for b in Bvals:
        ev = {(a, c, d) for (a, bb, c, d) in S if bb == b and a in anchor_b}
        if b in L[Fs]:
            ev |= {("*", c, d) for (c, d) in Fb[(Fs, b)]}
        else:
            ev |= {("*", 0, 0)}
        blocks[b] = one_branch(ev)
    Ykeys = Bvals
    Ys = [dict(zip(Ykeys, combo)) for combo in product(*[blocks[b][0] for b in Ykeys])]
    Zs = [dict(zip(Ykeys, combo)) for combo in product(*[blocks[b][1] for b in Ykeys])]
    roots = {"Y": [tuple(sorted(y.items())) for y in Ys], "Z": [tuple(sorted(z.items())) for z in Zs], "W": [0], "V": [0]}

    def KA(y, z):
        y, z = dict(y), dict(z)
        for b in Bvals:
            o = z[b][y[b]]
            if o != "*":
                return {o}
        return {Fs}

    # z entries are dicts; make them hashable-safe by converting on the fly
    def KB(a, w, v):
        return {anchor_b[a]} if a in anchor_b else L[Fs]

    def KC(b, y, w):
        return {dict(y)[b]}

    def KD(b, c, z, v):
        o = dict(z)[b][c]
        a = o if o != "*" else Fs
        if o == "*":
            check(b in L[Fs], "* reached at a b not allowed for F")
        return blocks[b][2][(o, c)]

    # dict values inside tuples are unhashable for sets of roots? roots only iterated, fine
    return roots, KA, KB, KC, KD, "anchors + one flexible: per-b blocks"


def rand_support(rng, nA, nB, nC, nD, Lsets=None):
    S = set()
    for a in range(nA):
        Ls = Lsets[a] if Lsets else [b for b in range(nB) if rng.random() < 0.5] or [rng.randrange(nB)]
        for b in Ls:
            cells = [(c, d) for c in range(nC) for d in range(nD) if rng.random() < 0.5] or [(rng.randrange(nC), rng.randrange(nD))]
            for (c, d) in cells:
                S.add((a, b, c, d))
    return S


def main():
    rng = random.Random(6262)
    # Theorem 5: random supports with a common h, including singleton alphabets and empty off-h slice
    n5 = 0
    for dims in [(1, 1, 1, 1), (1, 3, 2, 2), (2, 1, 2, 2), (2, 2, 2, 2), (3, 2, 2, 2), (3, 3, 2, 1), (2, 3, 3, 2), (4, 2, 2, 2)]:
        for _ in range(60):
            nA, nB, nC, nD = dims
            S = rand_support(rng, *dims)
            h = rng.randrange(nB)
            for a in {e[0] for e in S}:
                S.add((a, h, rng.randrange(nC), rng.randrange(nD)))
            roots, KA, KB, KC, KD = thm5_model(S)
            check(support("G_e", roots, KA, KB, KC, KD) == S, f"thm5 {dims}")
            n5 += 1
    # H supports: product (A,B) projection, arbitrary nonempty fibers
    nH = 0
    for dims in [(2, 2, 2, 2), (3, 2, 2, 2), (2, 3, 2, 2), (3, 3, 2, 2), (5, 2, 2, 2)]:
        nA, nB, nC, nD = dims
        for _ in range(60):
            SA = [a for a in range(nA) if rng.random() < 0.7] or [0]
            SB = [b for b in range(nB) if rng.random() < 0.7] or [0]
            S = set()
            for a in SA:
                for b in SB:
                    cells = [(c, d) for c in range(nC) for d in range(nD) if rng.random() < 0.5] or [(0, 0)]
                    S |= {(a, b, c, d) for (c, d) in cells}
            roots, KA, KB, KC, KD = thm5_model(S)
            check(support("G_e", roots, KA, KB, KC, KD) == S, "H support")
            nH += 1
    print(f"Theorem 5: {n5} common-h supports and {nH} random H supports realized exactly by G_e")

    # binary-A lemma, both graphs: exhaustive over all supports at (2,2,2,1) and (2,3,1,1), random at larger
    nb = 0
    for dims in [(2, 2, 2, 1), (2, 3, 1, 1), (2, 2, 1, 2)]:
        nA, nB, nC, nD = dims
        cells = list(product(range(nA), range(nB), range(nC), range(nD)))
        for mask in range(1, 1 << len(cells)):
            S = {cells[i] for i in range(len(cells)) if mask >> i & 1}
            for g in ("G_a", "G_c"):
                r = binA_model(S, g)
                check(support(g, *r) == S, f"binA {g} {sorted(S)}")
            nb += 1
    for _ in range(400):
        dims = (2, rng.randint(1, 4), rng.randint(1, 3), rng.randint(1, 2))
        S = rand_support(rng, *dims)
        for g in ("G_a", "G_c"):
            check(support(g, *binA_model(S, g)) == S, "binA random")
        nb += 1
    print(f"binary-A support lemma: {nb} supports (exhaustive at (2,2,2,1),(2,3,1,1),(2,2,1,2)) realized exactly by both G_a and G_c")

    # Theorem 9: every L-structure for 3 symbols over |B|=3 and |B|=4, random fibers
    counts = {}
    n9 = 0
    for nB in (2, 3, 4):
        subsets = [s for m in range(1, 1 << nB) for s in [[b for b in range(nB) if m >> b & 1]]]
        for Ls in product(subsets, repeat=3):
            reps = 2 if nB <= 3 else 1
            for _ in range(reps):
                nC, nD = rng.randint(1, 2), rng.randint(1, 2)
                S = rand_support(rng, 3, nB, nC, nD, Lsets=Ls)
                r = thm9_model(S)
                got = support("G_e", *r[:5])
                check(got == S, f"thm9 [{r[5]}] L={Ls}")
                counts[r[5]] = counts.get(r[5], 0) + 1
                n9 += 1
    # exhaustive small: all supports with A ternary, B ternary, C=D=1
    for mask in range(1, 1 << 9):
        S = {(a, b, 0, 0) for a in range(3) for b in range(3) if mask >> (3 * a + b) & 1}
        if len({e[0] for e in S}) < 1:
            continue
        r = thm9_model(S)
        check(support("G_e", *r[:5]) == S, "thm9 exhaustive")
        counts[r[5]] = counts.get(r[5], 0) + 1
        n9 += 1
    print(f"Theorem 9: {n9} supports with <=3 A symbols realized exactly by G_e; branches {counts}")
    for k in ("no singleton: injective plans", "one singleton, h private", "one singleton, one other allows h",
              "all singletons: grouped one-branch", "anchors + one flexible: per-b blocks", "common h (Thm 5)"):
        check(counts.get(k, 0) > 0, "branch not exercised: " + k)
    print("ALL SUPPORT CHECKS PASSED")


if __name__ == "__main__":
    main()
