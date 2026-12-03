"""Audit 65 driver for G_g. Run: ulimit -v 8000000; uv run --no-project python -O test_gg.py"""
import itertools
import random
import sys
import time

from construct import CheckError, build, check, run_gg

T0 = time.time()
STATS = {}
TOT = {"supports": 0, "runs": 0, "tuples": 0}


def subsets(xs, rng, kmax=None):
    k = rng.randint(1, kmax or len(xs))
    return set(rng.sample(xs, min(k, len(xs))))


def make(rng, nA, nB, nC, nD, p_anchor=0.4, dmode="rand", kmaxC=None, Lsizes=None):
    S = set()
    Bs, Cs, Ds = list(range(nB)), list(range(nC)), list(range(nD))
    for a in range(nA):
        if rng.random() < p_anchor or nB == 1:
            L = {rng.choice(Bs)}
        else:
            L = set(rng.sample(Bs, rng.randint(2, nB if Lsizes is None else min(Lsizes, nB))))
        for b in L:
            for c in subsets(Cs, rng, kmaxC):
                if dmode == "A":
                    ds = {a}
                elif dmode == "const":
                    ds = {0}
                else:
                    ds = subsets(Ds, rng)
                for d in ds:
                    S.add((a, b, c, d))
    return frozenset(S)


def gh_empty_outer(rng):
    nB = rng.randint(3, 5)
    S = set()
    for a in range(rng.randint(2, 7)):
        L = rng.sample(range(nB), rng.randint(2, min(3, nB)))
        for b in L:
            for c in subsets(list(range(rng.randint(1, 4))), rng):
                S.add((a, b, c, rng.choice([0, a])))
    return frozenset(S)


def multi_bad(rng):
    """Many grounded tags at h=0, anchors at 1..3, flexible primaries avoiding pins."""
    nC = rng.randint(4, 5)
    S = set()
    a = 0
    for _ in range(2):  # h-anchors covering all tags
        for c in range(nC):
            if rng.random() < 0.8 or c == 0:
                S.add((a, 0, c, a))
        a += 1
    for b in (1, 2, 3):
        for _ in range(rng.randint(1, 2)):
            for c in subsets(list(range(nC)), rng, 3):
                S.add((a, b, c, a))
            a += 1
    for _ in range(rng.randint(2, 5)):
        for c in subsets(list(range(nC)), rng, 2):
            S.add((a, 0, c, a))
        for b in (1, 2, 3):
            for c in subsets(list(range(nC)), rng, 1):
                S.add((a, b, c, a))
        a += 1
    return frozenset(S)


def ungr(rng):
    """Ungrounded primary indices with common grounded outputs, plus anchors elsewhere."""
    S = set()
    a = 0
    nB = rng.randint(2, 4)
    for _ in range(rng.randint(1, 2)):  # h-anchors at 0 with tags {0,1}
        for c in (0, 1):
            S.add((a, 0, c, a))
        a += 1
    for b in range(1, nB):
        for _ in range(rng.randint(1, 3)):  # anchors at b sharing tags in {0,1}
            for c in subsets([0, 1], rng):
                S.add((a, b, c, a))
            a += 1
    common = {b: subsets([0, 1], rng) for b in range(1, nB)}
    for _ in range(rng.randint(2, 4)):  # flexible primaries at ungrounded {2,3}
        for c in subsets([2, 3], rng):
            S.add((a, 0, c, a))
        for b in range(1, nB):
            if rng.random() < 0.85:
                extra = {2} if rng.random() < 0.4 else set()
                for c in common[b] | extra:
                    S.add((a, b, c, a))
        a += 1
    if nB >= 3 and rng.random() < 0.5:  # an outer symbol
        for b in (1, 2):
            S.add((a, b, rng.choice([0, 1, 2]), a))
    return frozenset(S)


def go(S, rng, cycle=False, seeds=1):
    TOT["supports"] += 1
    for _ in range(seeds):
        sub = random.Random(rng.random())
        ok, n, K = run_gg(S, sub, cycle=cycle, stats=STATS)
        TOT["runs"] += 1
        TOT["tuples"] += n


def size_ok(S, rng, limit):
    K = build(S, random.Random(0))
    return len(K["rows"]) * len(K["cols"]) * len(K["X"]) <= limit


def main():
    rng = random.Random(65)
    # 1. exhaustive small cardinalities
    for (nA, nB, nC, nD) in [(2, 2, 2, 1), (3, 2, 2, 1), (2, 3, 2, 1), (2, 2, 3, 1),
                             (3, 3, 1, 1), (4, 3, 1, 1), (3, 4, 1, 1), (2, 4, 2, 1)]:
        cells = list(itertools.product(range(nA), range(nB), range(nC), range(nD)))
        cnt = 0
        for mask in range(1, 1 << len(cells)):
            S = frozenset(c for k, c in enumerate(cells) if mask >> k & 1)
            go(S, rng)
            cnt += 1
        print(f"exhaustive {(nA, nB, nC, nD)}: {cnt} supports ok  t={time.time() - T0:.0f}s", flush=True)
    # 2. structured adversarial families, several random constructions each
    fams = [("Gh_empty_outer", gh_empty_outer, 300), ("multi_bad", multi_bad, 300), ("ungr", ungr, 400)]
    for name, f, N in fams:
        for _ in range(N):
            S = f(rng)
            go(S, rng, cycle=not size_ok(S, rng, 400000), seeds=3)
        print(f"family {name}: {N} supports x3 ok  t={time.time() - T0:.0f}s", flush=True)
    # 3. random, moderate and large
    n = 0
    for _ in range(600):
        nA, nB, nC, nD = rng.randint(1, 7), rng.randint(1, 4), rng.randint(1, 4), rng.randint(1, 3)
        S = make(rng, nA, nB, nC, nD, p_anchor=rng.choice([0.2, 0.5, 0.8]),
                 dmode=rng.choice(["rand", "A", "const"]), kmaxC=rng.choice([1, 2, None]))
        go(S, rng, cycle=False if size_ok(S, rng, 300000) else True, seeds=2)
        n += 1
    print(f"random moderate: {n} ok  t={time.time() - T0:.0f}s", flush=True)
    nl = {"product": 0, "cycle": 0, "skipped": 0}
    maxdims = [0, 0, 0]
    for _ in range(1500):
        nA, nB, nC, nD = rng.randint(6, 10), rng.randint(3, 5), rng.randint(3, 5), rng.randint(1, 4)
        S = make(rng, nA, nB, nC, nD, p_anchor=rng.choice([0.1, 0.3, 0.6]),
                 dmode=rng.choice(["rand", "A"]), kmaxC=rng.choice([1, 2, 3]), Lsizes=rng.choice([2, 3, 5]))
        if size_ok(S, rng, 400000):
            go(S, rng, cycle=False, seeds=2)
            nl["product"] += 1
        elif size_ok(S, rng, 10 ** 9):
            K = build(S, random.Random(0), cycle=True)
            if len(K["rows"]) * len(K["cols"]) * len(K["X"]) <= 1500000:
                go(S, rng, cycle=True)
                nl["cycle"] += 1
            else:
                nl["skipped"] += 1
        A_ = {t[0] for t in S}; B_ = {t[1] for t in S}; C_ = {t[2] for t in S}
        maxdims = [max(maxdims[0], len(A_)), max(maxdims[1], len(B_)), max(maxdims[2], len(C_))]
    print(f"random large: {nl}, max used |A|,|B|,|C| = {maxdims}  t={time.time() - T0:.0f}s", flush=True)
    print("TOTAL", TOT)
    print("COVERAGE", dict(sorted(STATS.items())))
    check(STATS.get("Gh_empty_outer", 0) > 0 and STATS.get("multi_bad", 0) > 0
          and STATS.get("shared_tag", 0) > 0 and STATS.get("ungr_U_wild_blocked", 0) > 0
          and STATS.get("ungr_U_nowild_blocked", 0) > 0, "coverage target missed")
    print("ALL PASS")


if __name__ == "__main__":
    main()
