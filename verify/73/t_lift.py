"""Audit 73, Section 1: two-group lift of Theorem 10 to m receivers.

Roots: Y on {A,T_1..T_k}, Z on {A,T_{k+1}..T_m}, X on {B,T_1..T_m}; arrows A->B,
B->T_j, T_i->T_j (i<j). Kernels receive only their parents:
  A(y,z), B(a,x), T_j(b, prefix, y, x) for j<=k, T_j(b, prefix, z, x) for j>k.
Private noise of suffix receivers is enumerated as a full-support set.
"""
import random
import sys
import itertools
from core import Construction, verify_gg, check, CheckError


def lift(S, m, k, rng, mut=frozenset(), rows_mode="cyclic"):
    Sp = {(w[0], w[1], tuple(w[2:2 + k]), 0) for w in S}
    con = Construction(Sp, rng, mode="gg", rows_mode=rows_mode)
    words = set(S)

    def T_prefix(j):  # j in 1..k ; parents (b, prefix, y, x)
        def ker(b, prefix, y, x):
            c = con.kC(b, y, x)
            check(isinstance(c, tuple) and len(c) == k, "C output not a k-tuple")
            if "coord0" in mut:
                return {c[0]}
            return {c[j - 1]}
        return ker

    def T_suffix(j):  # j in k+1..m ; parents (b, prefix, z, x)
        def ker(b, prefix, z, x):
            check(len(prefix) == j - 1, "prefix length")
            c = tuple(prefix[:k])
            xx = ("none",) if "nodec" in mut else x
            a = con.kdec(b, c, z, xx)
            v = tuple(prefix)
            if "prefix1" in mut:
                v = tuple(prefix[:k + 1])
            if "marg" in mut:
                v = tuple(prefix[:k])
            # coordinate T_j of a word w is w[1 + j]
            opts = {w[1 + j] for w in words if w[0] == a and w[1] == b and tuple(w[2:2 + len(v)]) == v}
            if not opts:
                return {("ERR",)}
            if "min" in mut:
                return {min(opts, key=repr)}
            return opts
        return ker

    kers = [None] + [T_prefix(j) if j <= k else T_suffix(j) for j in range(1, m + 1)]
    gen = set()
    bad = 0
    ntup = 0
    for y in range(len(con.rows)):
        for z in range(len(con.cols)):
            a = con.kA(y, z)
            for x in con.X:
                ntup += 1
                b = con.kB_gg(a, x)
                # decoding identity on every root tuple
                c = con.kC(b, y, x)
                if con.kdec(b, c, z, x) != a:
                    bad += 1
                partial = [()]
                for j in range(1, m + 1):
                    new = []
                    for pre in partial:
                        if j <= k:
                            outs = kers[j](b, pre, y, x)
                        else:
                            outs = kers[j](b, pre, z, x)
                        for s in outs:
                            new.append(pre + (s,))
                    partial = new
                for pre in partial:
                    w = (a, b) + pre
                    if w not in words:
                        bad += 1
                    gen.add(w)
    return bad == 0 and gen == words, ntup, bad


def rand_support(rng, m, nA, nB, nT, fam):
    if fam == "uniform":
        cells = list(itertools.product(range(nA), range(nB), *[range(nT)] * m))
        dens = rng.choice([0.03, 0.08, 0.2, 0.4])
        S = {w for w in cells if rng.random() < dens}
    elif fam == "late":  # A recoverable only from the last coordinate; early coords nearly constant
        S = set()
        for a in range(nA):
            for b in range(nB):
                if rng.random() < 0.6:
                    for _ in range(rng.randint(1, 3)):
                        w = [0] * m
                        for i in range(m - 1):
                            w[i] = 0 if rng.random() < 0.8 else rng.randrange(nT)
                        w[m - 1] = a % nT
                        S.add((a, b) + tuple(w))
    elif fam == "chain":  # sparse dependent suffixes: t_{j} = g(t_{j-1}) mostly
        S = set()
        for a in range(nA):
            Lb = rng.sample(range(nB), rng.randint(1, nB))
            for b in Lb:
                for _ in range(rng.randint(1, 3)):
                    t = [rng.randrange(nT)]
                    for i in range(1, m):
                        t.append((t[-1] + a + b) % nT if rng.random() < 0.7 else rng.randrange(nT))
                    S.add((a, b) + tuple(t))
    elif fam == "outer":  # many two-branch symbols, few anchors
        S = set()
        for a in range(nA):
            Lb = rng.sample(range(nB), min(nB, rng.choice([1, 2, 2, 2])))
            for b in Lb:
                for _ in range(rng.randint(1, 2)):
                    S.add((a, b) + tuple(rng.randrange(nT) for _ in range(m)))
    if not S:
        S = {(0, 0) + (0,) * m}
    return S


def main():
    rng = random.Random(73010)
    total_t = 0
    for (m, k, N) in [(2, 1, 400), (3, 1, 300), (3, 2, 300), (4, 1, 250), (4, 2, 250), (4, 3, 250),
                      (5, 1, 120), (5, 2, 120), (5, 3, 120), (5, 4, 120)]:
        npass = 0
        for it in range(N):
            fam = rng.choice(["uniform", "late", "chain", "outer"])
            nA = rng.randint(1, 6); nB = rng.randint(1, 4)
            nT = 2 if m >= 4 else rng.randint(2, 3)
            S = rand_support(rng, m, nA, nB, nT, fam)
            ok, nt, bad = lift(S, m, k, rng, rows_mode=rng.choice(["cyclic", "product"]) if m <= 3 else "cyclic")
            check(ok, f"lift failed m={m} k={k} S={sorted(S)} bad={bad}")
            npass += ok; total_t += nt
        print(f"m={m} k={k}: {npass}/{N} supports exact", flush=True)
    print("total (y,z,x) root tuples (each with all private-noise branches):", total_t)

    # Six-event table of Report 66 Section 2: realizable once one group has >= 2 receivers
    six = {("x", 0, 0, 0, 0, 0), ("y", 1, 0, 0, 0, 0), ("F", 0, 1, 0, 0, 0), ("F", 1, 0, 1, 0, 0),
           ("G", 0, 0, 0, 0, 1), ("G", 1, 0, 0, 1, 0)}
    for k in (1, 2, 3):
        for rep in range(20):
            ok, nt, bad = lift(six, 4, k, rng, rows_mode="product")
            check(ok, f"six-event lift failed k={k}")
        print(f"six-event support realized by two groups sizes ({k},{4 - k}) (r={max(k, 4 - k)}): 20/20")

    # mutations
    for mut in ["coord0", "min", "nodec", "prefix1", "marg"]:
        for (m, k) in [(3, 1), (4, 2), (5, 2)]:
            caught = 0
            N = 60
            for it in range(N):
                S = rand_support(rng, m, rng.randint(2, 5), rng.randint(2, 3), 2, rng.choice(["uniform", "chain", "outer"]))
                try:
                    ok, nt, bad = lift(S, m, k, rng, mut={mut})
                except CheckError:
                    ok = False
                caught += (not ok)
            print(f"mutation {mut} (m={m},k={k}): caught {caught}/{N}", flush=True)


if __name__ == "__main__":
    main()
