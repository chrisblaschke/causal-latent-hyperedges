"""Audit 62: exact evaluators for the four-node mDAGs.

Probability mode: roots are lists of (value, Fraction prob); kernels return dict out->Fraction.
Support mode: roots are lists of values (full support); kernels return sets.
Each graph's evaluator calls kernels with exactly that graph's parent lists, so a
construction cannot read a parent it does not have.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict


def check(cond, msg):
    if not cond:
        raise RuntimeError("CHECK FAILED: " + msg)


def kernel_ok(dist, what):
    check(all(p >= 0 for p in dist.values()), what + " negative")
    check(sum(dist.values()) == 1, what + f" not normalized: {sum(dist.values())}")


def root_ok(root, what):
    check(all(p >= 0 for _, p in root), what + " negative")
    check(sum(p for _, p in root) == 1, what + " root not normalized")


# parent lists (roots named as in Report 60)
GRAPHS = {
    # name: (roots, A-args, B-args, C-args, D-args); args index into ('a','b','c') + root names
    "G_e": (("Y", "Z", "W", "V"), ("Y", "Z"), ("a", "W", "V"), ("b", "Y", "W"), ("b", "c", "Z", "V")),
    "G_f": (("Y", "Z", "W", "V", "T"), ("Y", "Z"), ("a", "W", "V"), ("b", "Y", "W", "T"), ("b", "c", "Z", "V", "T")),
    "G_g": (("Y", "Z", "X"), ("Y", "Z"), ("a", "X"), ("b", "X", "Y"), ("b", "c", "X", "Z")),
    "G_a": (("Y", "Z", "W"), ("Y", "Z"), ("a", "W"), ("b", "Y", "W"), ("b", "c", "Z")),
    "G_c": (("Y", "Z", "V"), ("Y", "Z"), ("a", "V"), ("b", "Y"), ("b", "c", "Z", "V")),
}


def joint(graph, roots, KA, KB, KC, KD):
    """Exact observational law. roots: dict name -> list of (value, prob)."""
    names, aA, aB, aC, aD = GRAPHS[graph]
    check(set(roots) == set(names), f"{graph}: roots {set(roots)} != {set(names)}")
    for nm in names:
        root_ok(roots[nm], nm)
    P = defaultdict(F)
    for combo in product(*[roots[nm] for nm in names]):
        env = {nm: v for nm, (v, _) in zip(names, combo)}
        pr = F(1)
        for _, p in combo:
            pr *= p
        if pr == 0:
            continue
        dA = KA(*[env[x] for x in aA]); kernel_ok(dA, "A")
        for a, pa in dA.items():
            if pa == 0:
                continue
            env["a"] = a
            dB = KB(*[env[x] for x in aB]); kernel_ok(dB, "B")
            for b, pb in dB.items():
                if pb == 0:
                    continue
                env["b"] = b
                dC = KC(*[env[x] for x in aC]); kernel_ok(dC, "C")
                for c, pc in dC.items():
                    if pc == 0:
                        continue
                    env["c"] = c
                    dD = KD(*[env[x] for x in aD]); kernel_ok(dD, "D")
                    for d, pd in dD.items():
                        if pd == 0:
                            continue
                        P[(a, b, c, d)] += pr * pa * pb * pc * pd
    return {k: v for k, v in P.items() if v != 0}


def support(graph, roots, KA, KB, KC, KD):
    """Exact support with full-support finite roots and set-valued (full-support) kernels."""
    names, aA, aB, aC, aD = GRAPHS[graph]
    check(set(roots) == set(names), f"{graph}: roots")
    S = set()
    for combo in product(*[roots[nm] for nm in names]):
        env = dict(zip(names, combo))
        sA = KA(*[env[x] for x in aA]); check(len(sA) > 0, "empty A kernel")
        for a in sA:
            env["a"] = a
            sB = KB(*[env[x] for x in aB]); check(len(sB) > 0, "empty B kernel")
            for b in sB:
                env["b"] = b
                sC = KC(*[env[x] for x in aC]); check(len(sC) > 0, "empty C kernel")
                for c in sC:
                    env["c"] = c
                    sD = KD(*[env[x] for x in aD])
                    check(len(sD) > 0, "empty D kernel on reachable input")
                    for d in sD:
                        S.add((a, b, c, d))
    return S


def point(x):
    return {x: F(1)}


def trivial_root():
    return [(None, F(1))]
