"""Audit 62: exact checks of the explicit realizations in Theorems 7, 8 (sufficiency, biased switches)
and Theorem 11 (sharpness n=m^m, group version n=m^k). Fractions only, runtime check().
"""
from fractions import Fraction as F
from itertools import product
from engine import check, joint, point, trivial_root


def U(vals):
    vals = list(vals)
    return [(v, F(1, len(vals))) for v in vals]


def switch_target(pA, r):
    """A ~ pA (dict), B indep with P(B=0)=r; (C,D)=(A,0) on B=0, (0,A) on B=1."""
    P = {}
    for a, pa in pA.items():
        if r:
            P[(a, 0, a, 0)] = P.get((a, 0, a, 0), F(0)) + pa * r
        if 1 - r:
            P[(a, 1, 0, a)] = P.get((a, 1, 0, a), F(0)) + pa * (1 - r)
    return {k: v for k, v in P.items() if v}


def bern(p, one, zero):
    out = {}
    if p:
        out[one] = p
    if 1 - p:
        out[zero] = out.get(zero, F(0)) + 1 - p
    return out


# ---- Theorem 7: G_f pad law (also G_b, G_d), G_g checkerboard ----
def t7_pad():
    s = F(2, 5)
    target = {}
    for a in range(3):
        target[(a, 0, a, 0)] = F(1, 3) * (1 - s)
        for c in range(3):
            target[(a, 1, c, a)] = F(1, 3) * s * F(1, 3)
    roots = {"Y": U(range(3)), "Z": trivial_root(), "W": trivial_root(), "V": trivial_root(), "T": U(range(3))}
    J = joint("G_f", roots, lambda y, z: point(y), lambda a, w, v: bern(1 - s, 0, 1),
              lambda b, y, w, t: point(y if b == 0 else (y + t) % 3),
              lambda b, c, z, v, t: point(0 if b == 0 else (c - t) % 3))
    check(J == target, "pad law")
    return "G_f one-time pad law realized exactly"


def t7_checkerboard():
    target = switch_target({a: F(1, 4) for a in range(4)}, F(1, 2))
    roots = {"Y": U(range(2)), "Z": U(range(2)), "X": U(range(2))}
    J = joint("G_g", roots, lambda y, z: point(2 * y + z),
              lambda a, x: point(x ^ (a >> 1) ^ (a & 1)),
              lambda b, x, y: point(2 * y + (b ^ x ^ y) if b == 0 else 0),
              lambda b, c, x, z: point(0 if b == 0 else 2 * (b ^ x ^ z) + z))
    check(J == target, "checkerboard")
    return "G_g checkerboard fair 4-switch realized exactly"


# ---- Theorem 8 sufficiency ----
def t8_case1(sqrts):
    """sqrts: dict symbol i (non-k) -> sqrt(p_i) as Fraction, sum <= 1; k = 'k'."""
    tot = sum(sqrts.values())
    check(tot <= 1, "condition 1")
    pA = {i: q * q for i, q in sqrts.items()}
    pA["k"] = 1 - sum(pA.values())
    target = switch_target(pA, F(1, 2))
    yz = [(i, q) for i, q in sqrts.items()] + ([("dummy", 1 - tot)] if tot < 1 else [])
    roots = {"Y": yz, "Z": yz, "X": U(range(2))}

    def KA(y, z):
        return point(y if (y == z and y != "dummy") else "k")

    def KB(a, x):
        return point(x ^ (a != "k"))

    def KC(b, x, y):
        if b == 1:
            return point(0)
        notk = b ^ x
        return point(y if notk else "k")

    def KD(b, c, x, z):
        if b == 0:
            return point(0)
        notk = b ^ x
        return point(z if notk else "k")

    J = joint("G_g", roots, KA, KB, KC, KD)
    check(J == target, f"t8 case1 {sqrts}")
    return pA


def t8_case2(alpha, beta):
    pA = {(y, z): (alpha if y == 0 else 1 - alpha) * (beta if z == 0 else 1 - beta) for y in range(2) for z in range(2)}
    target = switch_target(pA, F(1, 2))
    roots = {"Y": [(0, alpha), (1, 1 - alpha)], "Z": [(0, beta), (1, 1 - beta)], "X": U(range(2))}
    J = joint("G_g", roots, lambda y, z: point((y, z)), lambda a, x: point(x ^ a[0] ^ a[1]),
              lambda b, x, y: point((y, b ^ x ^ y) if b == 0 else 0),
              lambda b, c, x, z: point(0 if b == 0 else (b ^ x ^ z, z)))
    check(J == target, "t8 case2")
    return pA


def biased(n, r):
    pA = {a: F(1, n) for a in range(n)}
    target = switch_target(pA, r)
    if r <= F(1, 2):  # G_a: A in Z (AD), BC root W proposes A for branch 0
        acc = n * r
        check(acc <= 1, "nr<=1")
        roots = {"Y": trivial_root(), "Z": U(range(n)), "W": U(range(n))}
        J = joint("G_a", roots, lambda y, z: point(z),
                  lambda a, w: bern(acc, 0, 1) if w == a else point(1),
                  lambda b, y, w: point(w if b == 0 else 0),
                  lambda b, c, z: point(0 if b == 0 else z))
    else:  # G_c: A in Y (AC), BD root V proposes A for branch 1
        acc = n * (1 - r)
        check(acc <= 1, "n(1-r)<=1")
        roots = {"Y": U(range(n)), "Z": trivial_root(), "V": U(range(n))}
        J = joint("G_c", roots, lambda y, z: point(y),
                  lambda a, v: bern(acc, 1, 0) if v == a else point(0),
                  lambda b, y: point(y if b == 0 else 0),
                  lambda b, c, z, v: point(0 if b == 0 else v))
    check(J == target, f"biased n={n} r={r}")


# ---- Theorem 11 sharpness: generic receiver model ----
def receiver_sharp(m, groups):
    """groups: partition of receivers 0..m-1 into k groups of size m-r. A coordinate g is a root for A and every
    receiver outside group g. X: root for B and all receivers. Check exact law: A uniform on m^k, B uniform indep,
    receiver B outputs A, others constant 0. Each node only reads its own parents."""
    k = len(groups)
    grp_of = {i: g for g, G in enumerate(groups) for i in G}
    # facet incidence check: each A coordinate reaches exactly r = m - |group| receivers, no A root reaches all
    r = m - len(groups[0])
    check(all(len(G) == m - r for G in groups), "equal groups")
    check(all(sum(1 for i in range(m) if grp_of[i] != g) == r for g in range(k)), "arity r")
    target = {}
    for A in product(range(m), repeat=k):
        for b in range(m):
            outs = tuple(A if i == b else 0 for i in range(m))
            target[(A, b, outs)] = F(1, m ** (k + 1))
    got = {}
    for L in product(range(m), repeat=k):
        for X in range(m):
            pr = F(1, m ** (k + 1))
            A = L  # A reads all its roots
            B = (X + sum(A)) % m  # B reads observed A and root X
            outs = []
            for i in range(m):
                seen = {g: L[g] for g in range(k) if g != grp_of[i]}  # receiver i's A-roots
                if B == i:
                    miss = grp_of[i]
                    val = (B - X - sum(seen.values())) % m  # B observed, X root
                    full = tuple(seen[g] if g != miss else val for g in range(k))
                    outs.append(full)
                else:
                    outs.append(0)
            key = (A, B, tuple(outs))
            got[key] = got.get(key, F(0)) + pr
    check(got == target, f"sharpness m={m} groups={groups}")
    return m ** k


def main():
    print(t7_pad())
    print(t7_checkerboard())
    pA = t8_case1({1: F(1, 2), 2: F(1, 2)})
    check(pA == {1: F(1, 4), 2: F(1, 4), "k": F(1, 2)}, "(1/2,1/4,1/4)")
    t8_case1({1: F(1, 3), 2: F(1, 3)})
    t8_case1({1: F(1, 4), 2: F(1, 4), 3: F(1, 4)})
    t8_case1({1: F(1, 5), 2: F(2, 5), 3: F(1, 5), 4: F(1, 10)})
    print("Theorem 8 case 1: (1/2,1/4,1/4), (7/9,1/9,1/9), (13/16,1/16^3), 5-symbol mix realized exactly in G_g")
    t8_case2(F(1, 2), F(1, 2)); t8_case2(F(1, 3), F(2, 5)); t8_case2(F(1, 7), F(5, 6))
    print("Theorem 8 case 2: three product 2x2 tables realized exactly in G_g")
    for n, r in [(3, F(1, 4)), (3, F(1, 3)), (4, F(1, 4)), (5, F(1, 5)), (3, F(3, 4)), (4, F(3, 4)), (2, F(1, 2)), (5, F(9, 10))]:
        biased(n, r)
    print("biased switches: n*min(r,1-r)<=1 realized exactly in G_a (r<=1/2) / G_c (r>1/2), incl. boundary cases")
    for m in (2, 3, 4):
        n = receiver_sharp(m, [[i] for i in range(m)])
        check(n == m ** m, "n=m^m")
        print(f"Theorem 11 sharpness m={m}, r={m-1}: n={n}=m^m realized exactly")
    n = receiver_sharp(4, [[0, 1], [2, 3]])
    check(n == 16 and n ** (4 - 2) == 4 ** 4, "group equality")
    n6 = receiver_sharp(6, [[0, 1, 2], [3, 4, 5]])
    check(n6 == 36 and n6 ** 3 == 6 ** 6, "group equality m=6")
    print("Theorem 11 group version: m=4,r=2 n=16 and m=6,r=3 n=36, equality in n^(m-r)=m^m")
    print("ALL CONSTRUCTION CHECKS PASSED")


if __name__ == "__main__":
    main()
