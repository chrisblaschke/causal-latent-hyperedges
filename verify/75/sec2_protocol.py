"""Audit 75: independent implementation of Report 74 Section 2 (pair-cover protocol), written from
the report's prose only, with full Cartesian-product exact replay and adversarial mutations.

Parent isolation: A gets the tuple of all used A-side root values; B gets (a, x);
receiver i gets (b, prefix, tuple of values of roots in V_i, x).  Static protocol data
(V, carriers, d, h, w0, label set, tie-breaks) is part of the function definitions.
Every free choice (anchor d, h, w0, carriers, outer branch picks, outer fiber picks) is
random but memoised, so it is adversarial yet a genuine function.
Unreachable branches return ERR, which can never be part of a word in S.
"""
import itertools
import random
import sys
import time
from collections import Counter

from common import check

ERR = "ERR"
NEU = ("N",)


class Protocol:
    def __init__(self, S, m, roots, rng, mut=frozenset()):
        self.S, self.m, self.mut, self.rng = S, m, mut, rng
        self.used = [r for r, R in enumerate(roots) if R]
        self.V = [[r for r in self.used if i in roots[r]] for i in range(m)]
        for i, j in itertools.combinations(range(m), 2):
            check(set(self.V[i]) & set(self.V[j]), "pair cover hypothesis")
        self.R, self.D = {}, {}
        for a, b, w in S:
            self.R.setdefault((a, b), set()).add(w)
            self.D.setdefault(a, set()).add(b)
        syms = sorted(self.D)
        anchors = [a for a in syms if len(self.D[a]) == 1]
        if anchors and "flex_base" in mut:
            flex = [a for a in syms if len(self.D[a]) >= 2]
            d = rng.choice(flex) if flex else rng.choice(anchors)
        else:
            d = rng.choice(anchors) if anchors else rng.choice(syms)
        self.d = d
        self.h = rng.choice(sorted(self.D[d]))
        self.w0 = rng.choice(sorted(self.R[(d, self.h)]))
        self.primary = {a for a in syms if self.h in self.D[a]}
        self.outer = [a for a in syms if a not in self.primary]
        plabels = []
        for a in sorted(self.primary):
            ws = sorted(self.R[(a, self.h)])
            if "one_word" in mut:
                ws = ws[:1]
            for w in ws:
                if (a, w) != (d, self.w0):
                    plabels.append(("P", a, w))
        self.labels = [NEU] + plabels + [("O", a) for a in self.outer]
        self.j = {}
        for t in plabels:
            w = t[2]
            diffs = [i for i in range(m) if w[i] != self.w0[i]]
            self.j[t] = (diffs[-1] if "last_diff" in mut else diffs[0]) if diffs else 0
        self.carrier = {}
        for j in range(m):
            for i in range(m):
                if i != j:
                    common = sorted(set(self.V[j]) & set(self.V[i]))
                    if "wrong_carrier" in mut:
                        bad = sorted(set(self.V[i]) - set(self.V[j]))
                        common = bad or common
                    self.carrier[(j, i)] = rng.choice(common)
        offh = sorted((a, b, w) for (a, b, w) in S if b != self.h)
        self.X = [None] + offh
        self._beta, self._ow = {}, {}

    # ---- A ---------------------------------------------------------------
    def active(self, vals):
        """vals: dict root -> label. Returns the active label or None."""
        cand = set(vals.values())
        act = []
        for t in cand:
            if t[0] == "P":
                if "global_act" in self.mut:
                    ok = all(vals[r] == t for r in self.used)
                else:
                    ok = all(vals[r] == t for r in self.V[self.j[t]])
                if ok:
                    act.append(t)
            elif t[0] == "O":
                scope = self.V[0] if "outer_local_act" in self.mut else self.used
                if all(vals[r] == t for r in scope):
                    act.append(t)
        check(len(act) <= 1 or self.mut, "exclusivity violated")
        return act[0] if act else None

    def A(self, vals):
        t = self.active(vals)
        return self.d if t is None else t[1]

    # ---- B ---------------------------------------------------------------
    def beta(self, a, x):
        key = (a, x)
        if key in self._beta:
            return self._beta[key]
        if x is not None and x[0] == a:
            b = x[1]
        elif a in self.primary:
            b = self.h
        else:
            Da = sorted(self.D[a])
            if (x is not None and x[0] in self.primary and len(Da) >= 2
                    and "no_avoid" not in self.mut):
                b = self.rng.choice([c for c in Da if c != x[1]])
            else:
                b = self.rng.choice(Da)
        self._beta[key] = b
        return b

    def outer_word(self, s, b, x):
        if x is not None and x[0] == s and x[1] == b:
            return x[2]
        key = (s, b, x)
        if (s, b) not in self.R:
            return (ERR,) * self.m
        if key not in self._ow:
            self._ow[key] = self.rng.choice(sorted(self.R[(s, b)]))
        return self._ow[key]

    # ---- receivers -------------------------------------------------------
    def T(self, i, b, prefix, local, x, stats=None):
        """local: tuple of labels of roots in V[i], ordered as V[i]."""
        Vi = self.V[i]
        if b == self.h:
            if prefix == self.w0[:i]:
                if "one_root" in self.mut:
                    view = {local[0]}
                else:
                    view = set(local)
                if len(view) == 1:
                    t = next(iter(view))
                    if t[0] == "P" and self.j[t] == i:
                        return t[2][i]
                return self.w0[i]
            j = next(k for k in range(i) if prefix[k] != self.w0[k])
            c = self.carrier[(j, i)]
            lab = local[Vi.index(c)] if c in Vi else NEU
            if lab[0] == "P":
                return lab[2][i]
            if stats is not None:
                stats["unreach_h"] += 1
            return ERR
        view = set(local)
        if len(view) == 1:
            t = next(iter(view))
            if t[0] == "O":
                s = t[1]
                if "no_rx_branch_test" in self.mut or self.beta(s, x) == b:
                    if self.beta(s, x) != b and stats is not None:
                        stats["false_outer_used"] += 1
                    return self.outer_word(s, b, x)[i]
                if stats is not None:
                    stats["false_outer_rejected"] += 1
        if x is not None and x[0] in self.primary and x[1] == b:
            return x[2][i]
        if stats is not None:
            stats["unreach_off"] += 1
        return ERR

    # ---- replay ----------------------------------------------------------
    def replay(self, stats=None):
        out = set()
        L = self.labels
        for combo in itertools.product(L, repeat=len(self.used)):
            vals = dict(zip(self.used, combo))
            a = self.A(vals)
            act = self.active(vals)
            locals_ = [tuple(vals[r] for r in self.V[i]) for i in range(self.m)]
            for x in self.X:
                b = self.beta(a, x)
                w = ()
                for i in range(self.m):
                    w = w + (self.T(i, b, w, locals_[i], x, stats),)
                out.add((a, b, w))
                if stats is not None:
                    stats["tuples"] += 1
                    if act is None and b != self.h:
                        stats["case3_offh_inactive"] += 1
                        if any(len(set(lc)) == 1 and next(iter(set(lc)))[0] == "O" for lc in locals_):
                            stats["case3_local_unanimous_outer"] += 1
                    if act is not None and act[0] == "P" and act[2] == self.w0 and b == self.h:
                        stats["active_label_equal_w0"] += 1
                    if act is not None and act[0] == "P" and act[1] == self.d and b == self.h:
                        stats["alt_h_word_of_d"] += 1
        return out

    def size(self):
        return len(self.labels) ** len(self.used) * len(self.X)


# --------------------------------------------------------------------------- supports
def rand_support(rng, m, nA, nB, k, fam):
    """Random nonempty support with families targeting the report's edge cases."""
    words = list(itertools.product(range(k), repeat=m))
    syms = [f"a{q}" for q in range(nA)]
    br = list(range(nB))
    S = set()
    for a in syms:
        if fam == "flexible" and nB >= 2:
            D = rng.sample(br, rng.randint(2, nB))
        elif fam == "outer_anchor" and nB >= 2:
            D = rng.sample(br, rng.choice([1, 1, 2]) if nB >= 2 else 1)
        else:
            D = rng.sample(br, rng.randint(1, nB))
        for b in D:
            nw = rng.choice([1, 1, 2, 3]) if fam in ("nondet", "multi_h") else rng.choice([1, 1, 2])
            for w in rng.sample(words, min(nw, len(words))):
                S.add((a, b, w))
    if fam == "shared_w0":
        # several symbols with identical word on a common branch
        b0 = rng.choice(br)
        w = rng.choice(words)
        for a in syms[: max(2, len(syms) - 1)]:
            S.add((a, b0, w))
    if fam == "shared_departure":
        b0 = rng.choice(br)
        base = rng.choice(words)
        for a in syms:
            v = list(base)
            v[rng.randrange(m)] = rng.randrange(k)
            S.add((a, b0, tuple(v)))
            S.add((a, b0, base))
    return S


ROOTSETS = {
    "G2_m2_single": (2, [{0, 1}]),
    "m2_redundant": (2, [{0, 1}, {0}, {1}, set()]),
    "G2_m3": (3, [{0, 1}, {0, 2}, {1, 2}]),
    "G2_m3_plus_unused": (3, [{0, 1}, {0, 2}, {1, 2}, set(), {2}]),
    "m3_mixed": (3, [{0, 1, 2}, {0, 1}, {2}]),
    "G2_m4": (4, [set(c) for c in itertools.combinations(range(4), 2)]),
    "m4_nonuniform": (4, [{0, 1, 2}, {0, 3}, {1, 3}, {2, 3}]),
    "G3_m4": (4, [set(c) for c in itertools.combinations(range(4), 3)]),
    "m5_triples": (5, [{0, 1, 2}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}]),
    "G2_m5": (5, [set(c) for c in itertools.combinations(range(5), 2)]),
    "fano_m7": (7, [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]),
}


def run_suite(rng):
    tot = Counter()
    fails = []
    plan = [
        # (rootset, m-alphabet k, nA range, nB range, families, count, max product)
        ("G2_m2_single", 2, (1, 5), (1, 3), None, 150, 4000),
        ("m2_redundant", 2, (1, 4), (1, 3), None, 120, 60000),
        ("G2_m3", 2, (1, 5), (1, 4), None, 700, 120000),
        ("G2_m3", 3, (1, 4), (1, 3), None, 200, 120000),
        ("G2_m3_plus_unused", 2, (1, 4), (1, 3), None, 120, 120000),
        ("m3_mixed", 2, (1, 5), (1, 4), None, 250, 120000),
        ("G2_m4", 2, (1, 3), (1, 3), None, 220, 150000),
        ("m4_nonuniform", 2, (1, 4), (1, 3), None, 250, 150000),
        ("G3_m4", 2, (1, 4), (1, 3), None, 200, 150000),
        ("m5_triples", 2, (1, 4), (1, 3), None, 150, 150000),
        ("G2_m5", 2, (1, 3), (1, 3), None, 60, 200000),
        ("fano_m7", 2, (1, 3), (1, 3), None, 60, 200000),
    ]
    fams = ["plain", "flexible", "outer_anchor", "nondet", "multi_h", "shared_w0", "shared_departure"]
    for name, k, (na0, na1), (nb0, nb1), _, count, cap in plan:
        m, roots = ROOTSETS[name]
        done = 0
        tries = 0
        while done < count and tries < count * 40:
            tries += 1
            fam = fams[tries % len(fams)]
            S = rand_support(rng, m, rng.randint(na0, na1), rng.randint(nb0, nb1), k, fam)
            P = Protocol(S, m, roots, random.Random(rng.random()))
            if P.size() > cap:
                continue
            st = Counter()
            out = P.replay(st)
            done += 1
            tot["supports"] += 1
            tot[f"supports_{name}"] += 1
            tot.update(st)
            # classify edge cases present in S
            if len(P.D[P.d]) >= 2:
                tot["flexible_base"] += 1
            if len(P.R[(P.d, P.h)]) >= 2:
                tot["d_multi_h_words"] += 1
            if any(len(P.D[a]) == 1 and next(iter(P.D[a])) != P.h for a in P.outer):
                tot["outer_anchor_present"] += 1
            if len({w for (a, b, w) in S}) < len(S):
                tot["shared_words"] += 1
            if len({b for (_, b, _) in S}) == 1:
                tot["singleton_B"] += 1
            if len(S) == 1:
                tot["singleton_S"] += 1
            if out != S:
                fails.append((name, sorted(S), sorted(out ^ S)))
        check(done == count, f"fixture quota not reached: {name} ({done}/{count})")
    return tot, fails


def run_mutations(rng):
    muts = ["global_act", "wrong_carrier", "one_word", "no_avoid", "no_rx_branch_test",
            "one_root", "flex_base", "last_diff", "outer_local_act"]
    res = {}
    for mu in muts:
        caught = n = 0
        for name in ("G2_m3", "m4_nonuniform", "G2_m4"):
            m, roots = ROOTSETS[name]
            got = 0
            tries = 0
            while got < 60 and tries < 3000:
                tries += 1
                fam = ["plain", "flexible", "outer_anchor", "multi_h", "shared_departure"][tries % 5]
                S = rand_support(rng, m, rng.randint(2, 4), rng.randint(2, 3), 2, fam)
                seed = rng.random()
                P = Protocol(S, m, roots, random.Random(seed), mut=frozenset([mu]))
                if P.size() > 60000:
                    continue
                got += 1
                n += 1
                try:
                    out = P.replay()
                except RuntimeError:
                    out = None
                if out != S:
                    caught += 1
        res[mu] = (caught, n)
    return res


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 75
    rng = random.Random(seed)
    t0 = time.time()

    # deterministic targeted instances first ------------------------------
    # Report 74 Section 1 table on G_2^(3)
    from common import TABLE8, table_events
    ev = table_events(TABLE8)
    for sd in range(40):
        P = Protocol(ev, 3, ROOTSETS["G2_m3"][1], random.Random(sd))
        check(P.replay() == ev, "8-event table via pair cover")
    print("8-event table realized by the pair-cover protocol on G_2^(3) for 40 random tie-breaks.")

    # Edge case 4 instance: flexible base, outer label locally unanimous, request for d off h.
    # symbols d (branches 0,1), s outer (branches 1,2), p primary (0,2)
    S4 = {("d", 0, (0, 0, 0)), ("d", 1, (1, 1, 1)), ("s", 1, (0, 1, 0)), ("s", 2, (1, 0, 1)),
          ("p", 0, (1, 1, 0)), ("p", 2, (0, 0, 1))}
    hits = Counter()
    for sd in range(60):
        P = Protocol(S4, 3, ROOTSETS["G2_m3"][1], random.Random(sd))
        st = Counter()
        check(P.replay(st) == S4, "edge case 4")
        hits.update(st)
    print("Edge case 4 (flexible base, falsely unanimous local outer label):",
          dict(case3=hits["case3_offh_inactive"], local_unanimous_outer=hits["case3_local_unanimous_outer"],
               rejected=hits["false_outer_rejected"]))
    check(hits["case3_local_unanimous_outer"] > 0 and hits["false_outer_rejected"] > 0, "edge 4 exercised")
    # Same support but with an outer anchor => d must be an anchor (edge case 5), and the
    # flex_base mutation must fail on it.
    S5 = S4 | {("o", 1, (1, 0, 0)), ("q", 2, (1, 1, 1))}
    bad = 0
    for sd in range(60):
        P = Protocol(S5, 3, ROOTSETS["G2_m3"][1], random.Random(sd))
        check(P.replay() == S5, "edge case 5")
        check(len(P.D[P.d]) == 1, "anchor base chosen")
        hits["outer_anchor_on_diversion"] += any(len(P.D[a]) == 1 for a in P.outer)
        Pm = Protocol(S5, 3, ROOTSETS["G2_m3"][1], random.Random(sd), mut=frozenset(["flex_base"]))
        bad += Pm.replay() != S5
    print(f"Edge case 5 (anchor base, outer anchor on a diversion branch): pass; flexible-base mutation fails {bad}/60")
    # Edge case 2: primary a != d sharing w0 on h; and edge case 3: d with several h-words
    S2 = {("d", 0, (0, 1, 0)), ("d", 0, (1, 1, 0)), ("d", 0, (0, 0, 1)),
          ("a", 0, (0, 1, 0)), ("a", 1, (1, 1, 1)), ("o", 1, (0, 0, 0)), ("o", 2, (1, 0, 0))}
    for sd in range(60):
        P = Protocol(S2, 3, ROOTSETS["G2_m3"][1], random.Random(sd))
        st = Counter()
        check(P.replay(st) == S2, "edge case 2/3")
    for mu in ("no_avoid", "no_rx_branch_test"):
        c = sum(Protocol(S4, 3, ROOTSETS["G2_m3"][1], random.Random(sd), mut=frozenset([mu])).replay() != S4
                for sd in range(60))
        print(f"  targeted mutation {mu} on the edge-case-4 support: caught {c}/60")
        check(c > 0, "targeted mutation")
    # G_2^(6): 15 roots, labels {neutral, one primary} or {neutral, one outer}
    g6 = 0
    m6 = [set(c) for c in itertools.combinations(range(6), 2)]
    for S6 in ({("d", 0, (0,) * 6), ("e", 0, (0, 0, 1, 1, 0, 1)), ("e", 1, (1,) * 6)},
               {("d", 0, (0,) * 6), ("d", 1, (1, 0, 1, 0, 1, 0)), ("o", 1, (0, 1, 1, 0, 0, 1)), ("o", 2, (1,) * 6)}):
        for sd in range(6):
            P = Protocol(S6, 6, m6, random.Random(sd))
            if P.size() <= 400000:
                check(P.replay() == S6, "G_2^(6)")
                g6 += 1
    print(f"G_2^(6) small-label instances: {g6} pass")
    print("Edge cases 2/3 (primary sharing w0, base with several h-words): pass on 60 tie-breaks")
    # |S| = 1 and singleton B
    for name in ROOTSETS:
        m, roots = ROOTSETS[name]
        S1 = {("z", 0, tuple([1] * m))}
        check(Protocol(S1, m, roots, random.Random(1)).replay() == S1, "|S|=1")
    print("|S| = 1 on every root structure: pass")

    tot, fails = run_suite(rng)
    print("\nRandom suite totals:")
    for kk in sorted(tot):
        print(f"  {kk}: {tot[kk]}")
    print("failures:", len(fails))
    for f in fails[:5]:
        print("  FAIL", f)
    check(not fails, "protocol failures")
    check(tot["unreach_h"] == 0 and tot["unreach_off"] == 0, "unreachable branch reached")
    check(tot["case3_local_unanimous_outer"] > 0, "edge 4 in random suite")

    print("\nMutations (caught / instances):")
    res = run_mutations(rng)
    for mu, (c, n) in res.items():
        print(f"  {mu}: {c}/{n}")
    print(f"\nsec2_protocol OK ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
