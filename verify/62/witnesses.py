"""Audit 62: exact evaluation of every numerical inequality certificate in Report 60.
Independent rebuild of each target table from its definition; Fractions only.
"""
from fractions import Fraction as F
from itertools import product


def check(cond, msg):
    if not cond:
        raise RuntimeError("CHECK FAILED: " + msg)


def switch_law(n, r, nC=None, nD=None):
    """A uniform on n, B indep with P(B=0)=r; (C,D)=(A,0) on B=0, (0,A) on B=1."""
    nC = nC or n
    nD = nD or n
    P = {}
    for a, b, c, d in product(range(n), range(2), range(nC), range(nD)):
        P[(a, b, c, d)] = F(0)
    for a in range(n):
        P[(a, 0, a, 0)] += F(1, n) * r
        P[(a, 1, 0, a)] += F(1, n) * (1 - r)
    return P


def mix(P, eps):
    N = len(P)
    return {k: (1 - eps) * v + eps * F(1, N) for k, v in P.items()}


def stats(P, n):
    """p_a, r_a, s_a, e0_a (B=0, C!=a), e1_a (B=1, (C,D)!=(0,a)) with targets c_a=d_a=a, c*=0."""
    out = {}
    for a in range(n):
        pa = sum(v for k, v in P.items() if k[0] == a)
        r = sum(v for k, v in P.items() if k[0] == a and k[1] == 0) / pa
        e0 = sum(v for k, v in P.items() if k[0] == a and k[1] == 0 and k[2] != a) / pa
        e1 = sum(v for k, v in P.items() if k[0] == a and k[1] == 1 and (k[2], k[3]) != (0, a)) / pa
        out[a] = (pa, r, 1 - r, e0, e1)
    return out


def sq_sum_sqrt_equal(terms):
    """(sum_a sqrt(t_a))^2 when all t_a are equal (checked)."""
    check(len(set(terms)) == 1, "terms not all equal")
    return len(terms) ** 2 * terms[0]


# 1. six-cell biased ternary certificate
P = switch_law(3, F(3, 5))
check(sum(P.values()) == 1, "norm")
check(sum(1 for v in P.values() if v > 0) == 6, "six cells")
check(sorted(set(v for v in P.values() if v > 0)) == [F(2, 15), F(1, 5)], "masses")
r = F(3, 5)
row = 2 * r          # two symbols sharing a row: q_i+q_j means
col = 3 * (1 - r)    # branch-1 decoding sum once A=g(Y)
check(row > 1 and col > 1, "six-cell")
print(f"six-cell: row conflict {row} > 1, column decoding sum {col} > 1")

# 2. Theorem 1: (sum sqrt p)^2 = 5 > 4
check(5 * 5 * F(1, 5) == 5 and 5 > 4, "thm1")
print("Theorem 1: (sum_a sqrt p_a)^2 = 5 > 4 = (row cap * col cap)")

# 3. Theorem 2: (sqrt(1/3)+sqrt(1/3))^2 = 4/3 > 1
v = 4 * F(1, 3)
check(v == F(4, 3) and v > 1, "thm2")
print(f"Theorem 2: pair bound squared {v} > 1")

# 4. positive ternary example
eps, tau, delta = F(1, 2000), F(1, 100), F(1, 10)
P6 = switch_law(3, F(1, 2))
Pm = mix(P6, eps)
check(len(Pm) == 54, "54 cells")
check(min(Pm.values()) == F(1, 108000), "min cell")
st = stats(Pm, 3)
for a, (pa, ra, sa, e0, e1) in st.items():
    check(pa == F(1, 3) and ra == F(1, 2), "A,B uniform indep")
    check(e0 == eps / 3 and e1 == 4 * eps / 9, f"errors {e0} {e1}")
lhs = 4 * (F(1, 3) - 2 * tau)
check(lhs == F(94, 75) and lhs > (1 + delta) ** 2, "pair overlap")
pair_err0 = 2 * F(1, 3) * st[0][3]
pair_err1 = 2 * F(1, 3) * st[0][4]
L = max(pair_err0, pair_err1) / (tau * delta)
check(L == F(4, 27), "L bound")
check(3 * L == F(4, 9) and 3 * L < F(1, 2), "pair-overlap sum")
print(f"positive ternary: e0={st[0][3]}, e1={st[0][4]}, 94/75>121/100, L_ij<={L}, sum {3*L} < 1/2, min cell {min(Pm.values())}")

# 5. Theorem 3 noisy witness (n=5)
P1 = switch_law(5, F(1, 2))
Pn = mix(P1, F(1, 20))
check(len(Pn) == 250 and min(Pn.values()) == F(1, 5000), "250 cells")
st = stats(Pn, 5)
terms = []
for a, (pa, ra, sa, e0, e1) in st.items():
    check((ra, e0, e1) == (F(1, 2), F(1, 50), F(3, 125)), "thm3 stats")
    t = ra * sa - sa * e0 - ra * e1
    terms.append(pa * max(t, F(0)))
val = sq_sum_sqrt_equal(terms)
check(val == F(57, 50) and val > 1, "thm3")
# noiseless version
st0 = stats(P1, 5)
val0 = sq_sum_sqrt_equal([pa * (ra * sa - sa * e0 - ra * e1) for (pa, ra, sa, e0, e1) in st0.values()])
check(val0 == F(5, 4), "thm3 noiseless")
print(f"Theorem 3: noiseless LHS^2={val0}, noisy (1/20) LHS^2={val} > 1, min cell 1/5000")

# 6. Theorem 6 binary witnesses
for r, name in ((F(3, 4), "G_a,b"), (F(1, 4), "G_c,d")):
    viol = 2 * r if r > F(1, 2) else 2 * (1 - r)
    check(viol == F(3, 2), name)
    Pb = mix(switch_law(2, r), F(1, 20))
    check(len(Pb) == 16 and min(Pb.values()) == F(1, 320), "16 cells")
    st = stats(Pb, 2)
    terms = []
    for a, (pa, ra, sa, e0, e1) in st.items():
        if r > F(1, 2):
            t = ra - e0 - ra * e1 / sa
        else:
            t = sa - e1 - sa * e0 / ra
        terms.append(pa * max(t, F(0)))
    val = sq_sum_sqrt_equal(terms)
    want = F(753, 560) if r > F(1, 2) else F(2297, 1680)
    check(val == want and val > 1, name + " noisy")
    print(f"Theorem 6 {name}: noiseless branch sum {viol}; noisy r_a={st[0][1]}, e0={st[0][3]}, e1={st[0][4]}, LHS^2={val} > 1")

# 7. Theorem 7 pad bound 3s<=1, s=2/5
s = F(2, 5)
check(3 * s == F(6, 5) and 3 * s > 1, "pad")
# rebuild pad law and confirm s/3 is the cell mass P(B=1,C=c,D=a|a)
pad = {}
for a, c in product(range(3), range(3)):
    pad[(a, 1, c, a)] = F(1, 3) * s * F(1, 3)
for a in range(3):
    pad[(a, 0, a, 0)] = F(1, 3) * F(3, 5)
check(sum(pad.values()) == 1, "pad norm")
check(all(pad[(a, 1, c, a)] / F(1, 3) == s / 3 for a in range(3) for c in range(3)), "pad cells")
print(f"Theorem 7 pad: P(B=1,C=c,D=a|a) = s/3 = {s/3}; 9*sqrt(s/3) <= 3 needs 3s<=1, but 3s = {3*s}")

# 8. Theorem 8 examples
from math import isqrt
def sqrt_frac(x):
    n, d = x.numerator, x.denominator
    rn, rd = isqrt(n), isqrt(d)
    return F(rn, rd) if rn * rn == n and rd * rd == d else None
# (1/2,1/4,1/4): k = 1/2-symbol, sum sqrt others = 1
check(sqrt_frac(F(1, 4)) * 2 == 1, "thm8 (1/2,1/4,1/4)")
# 3 equiprobable: (2/sqrt3)^2 = 4/3 > 1 for every k
check(4 * F(1, 3) > 1, "thm8 three")
# 5 equiprobable: (4/sqrt5)^2 = 16/5 > 1
check(16 * F(1, 5) > 1, "thm8 five")
print("Theorem 8 examples: (1/2,1/4,1/4) passes cond 1 with equality; 3 and 5 equiprobable fail cond 1 (4/3, 16/5 > 1)")

# 9. Theorem 11 noisy family: n=m^m+1, eps=1/(2m(m-1)n): n(1-m eps)^(m-1) > m^m exactly
for m in range(2, 9):
    n = m ** m + 1
    e = F(1, 2 * m * (m - 1) * n)
    exact = n * (1 - m * e) ** (m - 1)
    bern = n * (1 - (m - 1) * m * e)
    check(bern == n - F(1, 2), "bernoulli value")
    check(exact >= bern > m ** m, f"m={m}")
    # condition (3) for uniform data with common total error e: n^(m-r)(1-me)^r <= m^m, r=m-1
    check(n * (1 - m * e) ** (m - 1) > m ** m, "violates (3)")
print("Theorem 11 noisy family: n(1-m eps)^(m-1) >= n-1/2 > m^m for m=2..8 (exact)")
print("ALL WITNESS CHECKS PASSED")
