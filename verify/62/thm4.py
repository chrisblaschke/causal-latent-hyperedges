"""Audit 62: Theorem 4 and its binary-A strengthening, rebuilt from the proof text.
G_e realizes every law with |A|<=2 and arbitrary finite B,C,D. Exact Fractions; the joint
law is recomputed by enumerating all root values and compared cell by cell with the target.
"""
import random
import sys
from fractions import Fraction as F
from itertools import product
from engine import check, joint, point, trivial_root


def marg(P, keep):
    out = {}
    for k, v in P.items():
        kk = tuple(k[i] for i in keep)
        out[kk] = out.get(kk, F(0)) + v
    return out


def cond(num, den):
    return num / den if den else None


def coupling_offdiag(mu, nu, nB):
    """Swap procedure from the proof of the strengthening."""
    pi = {(i, j): mu[i] * nu[j] for i in range(nB) for j in range(nB)}
    for _ in range(100000):
        diag = [b for b in range(nB) if pi[(b, b)] > 0]
        if not diag:
            break
        b = diag[0]
        cands = [(i, j) for i in range(nB) for j in range(nB) if i != b and j != b and pi[(i, j)] > 0]
        check(cands, "swap lemma: no (i,j) cell with positive mass")  # the lemma says this never happens
        cands.sort(key=lambda ij: (ij[0] == ij[1], ij))  # any choice works; prefer off-diagonal
        i, j = cands[0]
        e = min(pi[(b, b)], pi[(i, j)])
        pi[(b, b)] -= e; pi[(i, j)] -= e; pi[(b, j)] += e; pi[(i, b)] += e
    else:
        raise RuntimeError("swap did not terminate")
    for b in range(nB):
        check(pi[(b, b)] == 0, "diag")
        check(sum(pi[(b, j)] for j in range(nB)) == mu[b], "margin mu")
        check(sum(pi[(i, b)] for i in range(nB)) == nu[b], "margin nu")
    return {k: v for k, v in pi.items() if v > 0}


def realize(P, nA, nB, nC, nD):
    """Return (roots, KA, KB, KC, KD, method) for G_e."""
    pA = {a: sum(v for k, v in P.items() if k[0] == a) for a in range(nA)}
    I = [a for a in range(nA) if pA[a] > 0]
    check(len(I) <= 2, "binary A only")
    pAB = marg(P, (0, 1)); pABC = marg(P, (0, 1, 2))

    def Pb_a(b, a):
        return pAB.get((a, b), F(0)) / pA[a]

    def Pc_ab(a, b):
        den = pAB.get((a, b), F(0))
        if den == 0:
            return point(0)
        return {c: pABC.get((a, b, c), F(0)) / den for c in range(nC)}

    def Pd_abc(a, b, c):
        den = pABC.get((a, b, c), F(0))
        if den == 0:
            return point(0)
        return {d: P.get((a, b, c, d), F(0)) / den for d in range(nD)}

    if len(I) == 1:
        a0 = I[0]
        roots = {"Y": trivial_root(), "Z": trivial_root(), "W": trivial_root(), "V": trivial_root()}
        return (roots, lambda y, z: point(a0), lambda a, w, v: {b: Pb_a(b, a0) for b in range(nB)},
                lambda b, y, w: Pc_ab(a0, b), lambda b, c, z, v: Pd_abc(a0, b, c), "single-A chain rule")

    mu = [Pb_a(b, I[0]) for b in range(nB)]
    nu = [Pb_a(b, I[1]) for b in range(nB)]
    heavy = [b for b in range(nB) if mu[b] + nu[b] >= 1]
    if heavy:
        h = heavy[0]
        off = [b for b in range(nB) if b != h]
        t = {a: {(b, c, d): P.get((a, b, c, d), F(0)) / pA[a] for b in off for c in range(nC) for d in range(nD)} for a in I}
        cells = [(b, c, d) for b in off for c in range(nC) for d in range(nD)]
        Q = {x: max(t[a][x] for a in I) for x in cells}
        tot = sum(Q.values())
        check(tot <= 1, f"envelope {tot} > 1")
        if cells:
            Q[cells[0]] += 1 - tot
            QBC = {(b, c): sum(Q[(b, c, d)] for d in range(nD)) for b in off for c in range(nC)}
            Wroot = [((b, c), p) for (b, c), p in QBC.items() if p > 0]
            keys = list(QBC)
            entry = []
            for bc in keys:
                if QBC[bc] > 0:
                    entry.append([(d, Q[bc + (d,)] / QBC[bc]) for d in range(nD) if Q[bc + (d,)] > 0])
                else:
                    entry.append([(0, F(1))])
            Vroot = []
            for combo in product(*entry):
                pr = F(1)
                for _, p in combo:
                    pr *= p
                Vroot.append((dict(zip(keys, [d for d, _ in combo])), pr))
        else:
            Wroot, Vroot = trivial_root(), trivial_root()
        # baseline one-branch law L(a,c,d) = P(a) P(c,d|a,h)
        L = {}
        for a in I:
            ph = pAB.get((a, h), F(0))
            for c in range(nC):
                for d in range(nD):
                    if ph > 0:
                        L[(a, c, d)] = pA[a] * P.get((a, h, c, d), F(0)) / ph
                    else:
                        L[(a, c, d)] = pA[a] if (c, d) == (0, 0) else F(0)
        LC = {c: sum(L[(a, c, d)] for a in I for d in range(nD)) for c in range(nC)}
        Yroot = [(c, LC[c]) for c in range(nC) if LC[c] > 0]
        zent = []
        for c in range(nC):
            if LC[c] > 0:
                zent.append([(a, sum(L[(a, c, d)] for d in range(nD)) / LC[c]) for a in I
                             if sum(L[(a, c, d)] for d in range(nD)) > 0])
            else:
                zent.append([(I[0], F(1))])
        Zroot = []
        for combo in product(*zent):
            pr = F(1)
            for _, p in combo:
                pr *= p
            Zroot.append((tuple(a for a, _ in combo), pr))

        def KA(y, z):
            return point(z[y])

        def KB(a, w, v):
            if w is None:
                return point(h)
            b, c = w
            d = v[w]
            q = Q[(b, c, d)]
            acc = t[a][(b, c, d)] / q if q > 0 else F(0)
            out = {h: 1 - acc}
            out[b] = out.get(b, F(0)) + acc
            return out

        def KC(b, y, w):
            return point(y) if b == h else point(w[1])

        def KD(b, c, z, v):
            if b == h:
                a = z[c]
                den = sum(L[(a, c, d)] for d in range(nD))
                return {d: L[(a, c, d)] / den for d in range(nD)} if den else point(0)
            return point(v[(b, c)])

        roots = {"Y": Yroot, "Z": Zroot, "W": Wroot, "V": Vroot}
        return roots, KA, KB, KC, KD, "heavy-h proposal"

    pi = coupling_offdiag(mu, nu, nB)
    roots = {"Y": [(a, pA[a]) for a in I], "Z": trivial_root(), "W": trivial_root(),
             "V": [(k, p) for k, p in pi.items()]}

    def KA(y, z):
        return point(y)

    def KB(a, w, v):
        return point(v[I.index(a)])

    def KC(b, y, w):
        return Pc_ab(y, b)

    def KD(b, c, z, v):
        check(v[0] != v[1], "collision")
        a = I[0] if v[0] == b else I[1]
        check(v[I.index(a)] == b, "D decode")
        return Pd_abc(a, b, c)

    return roots, KA, KB, KC, KD, "noncollision coupling"


def rand_law(rng, nA, nB, nC, nD, zero_frac):
    cells = list(product(range(nA), range(nB), range(nC), range(nD)))
    w = {k: (0 if rng.random() < zero_frac else rng.randint(1, 6)) for k in cells}
    if sum(w.values()) == 0:
        w[cells[0]] = 1
    s = sum(w.values())
    return {k: F(v, s) for k, v in w.items() if v}


def law_from_cond(pA, pB_a, rest_rng, nC, nD, zero_frac=0.3):
    P = {}
    for a, pa in enumerate(pA):
        for b, pb in enumerate(pB_a[a]):
            w = {(c, d): (0 if rest_rng.random() < zero_frac else rest_rng.randint(1, 5)) for c in range(nC) for d in range(nD)}
            if sum(w.values()) == 0:
                w[(0, 0)] = 1
            s = sum(w.values())
            for (c, d), x in w.items():
                if x and pa * pb:
                    P[(a, b, c, d)] = pa * pb * F(x, s)
    return P


def verify(P, dims):
    roots, KA, KB, KC, KD, method = realize(P, *dims)
    J = joint("G_e", roots, KA, KB, KC, KD)
    tgt = {k: v for k, v in P.items() if v}
    check(J == tgt, f"mismatch ({method}) dims={dims}")
    return method


def main():
    rng = random.Random(62)
    counts = {}
    n = 0
    dims_list = [(2, 1, 2, 2), (2, 2, 2, 2), (2, 2, 3, 2), (2, 2, 2, 3), (2, 3, 2, 2), (2, 3, 1, 3), (2, 4, 2, 2), (1, 3, 2, 2), (2, 2, 1, 1)]
    for dims in dims_list:
        for zf in (0.0, 0.3, 0.6):
            for _ in range(6):
                P = rand_law(rng, *dims, zf)
                m = verify(P, dims); counts[m] = counts.get(m, 0) + 1; n += 1
    # structured cases
    half = F(1, 2)
    special = [
        ("balanced binary B, P(B=1|a)=1/2 both", [half, half], [[half, half], [half, half]], 2, 2),
        ("balanced, A biased", [F(1, 5), F(4, 5)], [[half, half], [half, half]], 3, 2),
        ("structural zero P(h|a)=0", [half, half], [[F(1), F(0)], [F(1, 3), F(2, 3)]], 2, 2),
        ("deterministic B=A", [F(1, 3), F(2, 3)], [[F(1), F(0)], [F(0), F(1)]], 2, 2),
        ("light case 3 B values", [half, half], [[half, half, F(0)], [F(1, 3), F(1, 3), F(1, 3)]], 2, 2),
        ("light case 4 B values", [F(2, 7), F(5, 7)], [[F(1, 4)] * 4, [F(1, 4)] * 4], 2, 2),
        ("light case disjoint B rows", [half, half], [[half, half, F(0), F(0)], [F(0), F(0), half, half]], 2, 2),
        ("one-sided zero A", [F(1), F(0)], [[F(1, 3), F(2, 3)], [half, half]], 2, 2),
    ]
    for name, pA, pB, nC, nD in special:
        for _ in range(4):
            P = law_from_cond(pA, pB, rng, nC, nD)
            m = verify(P, (len(pA), len(pB[0]), nC, nD)); counts[m] = counts.get(m, 0) + 1; n += 1
    print(f"Theorem 4 + strengthening: {n} target laws reconstructed exactly in G_e; methods {counts}")
    check(counts.get("noncollision coupling", 0) > 0 and counts.get("heavy-h proposal", 0) > 0, "both cases exercised")
    print("ALL THM4 CHECKS PASSED")


if __name__ == "__main__":
    main()
