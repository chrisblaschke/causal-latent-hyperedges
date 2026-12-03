#!/usr/bin/env python3
"""Audit 96: fresh exact checks of Report 93's proposed Manuscript 1 Section 12.

Written for Audit 96 without reading or importing scratch/93-m1-expansion code.
Standard library only.  Every probability is a Fraction or an integer.  Every
guard is an explicit `check` (survives `python -O`).

Design: a small lazy probability engine.  Each observed node is a Python
function that may only (a) read its declared observed parents, (b) read entries
of latent roots incident to it, (c) draw private coins.  Root entry laws are
owned by the root registry, never by the reader.  Any attempt to read a
non-incident root or a non-parent raises `Violation`.  The engine enumerates
exactly every queried random entry, so a mechanism that reads an entry it is
not entitled to cannot pass.

Sections:
  S1  binary saturation lemma (heavy and light branches, edge cases, mutations)
  S2  integer list capacity lemma: probes of every intermediate claim on finite
      realizations (k_a, F, decoder kernel with private coins, lists, Finner)
  S3  Theorem 16: binary endpoint lifts realized on the graph; two-read LP
      uniqueness by exact vertex enumeration; score, sharpness, TV transfer;
      known-marginal variant; flips; quadratic sensitivity; Table III numbers
  S4  Theorem 17: mixed-radix simulator laws (m=3,4, nonproduct p), induction,
      factorial radices, upper-bound biases, mutations, list-optimal upper bound
  S5  Audit-80 disposition: Birkhoff padding, grouped simulator, s=r+1 biases,
      codeword bins, radices of (1/6,1/3,1/2)
"""
import itertools
import os
import random
import resource
import sys
from collections import defaultdict
from fractions import Fraction as Fr
from math import factorial, prod

ONE, ZERO = Fr(1), Fr(0)
NCHK = 0
COUNTS = defaultdict(int)
SECTION = ['init']


class CheckError(Exception):
    pass


class Violation(Exception):
    pass


def check(ok, msg='check failed'):
    global NCHK
    NCHK += 1
    COUNTS[SECTION[0]] += 1
    if not ok:
        raise CheckError(msg)


def floor_fr(x):
    return x.numerator // x.denominator


# ---------------------------------------------------------------- engine ----

class Need(Exception):
    def __init__(self, key, dist):
        super().__init__()
        self.key, self.dist = key, dist


class Graph:
    """nodes in topological order; parents: node -> set; roots: name -> (incident, distf, labels)."""

    def __init__(self, nodes, parents, roots):
        self.nodes = list(nodes)
        self.parents = {v: frozenset(parents.get(v, ())) for v in self.nodes}
        self.roots = roots
        for name, (inc, _, _) in roots.items():
            check(set(inc) <= set(self.nodes), 'root incidence outside graph')


class Ctx:
    __slots__ = ('g', 'node', 'assign', 'vals')

    def __init__(self, g, node, assign, vals):
        self.g, self.node, self.assign, self.vals = g, node, assign, vals

    def obs(self, v):
        if v not in self.g.parents[self.node]:
            raise Violation(f'{self.node} read non-parent {v}')
        return self.vals[v]

    def root(self, name, label):
        inc, distf, _ = self.g.roots[name]
        if self.node not in inc:
            raise Violation(f'{self.node} read non-incident root {name}')
        key = (name, label)
        if key in self.assign:
            return self.assign[key]
        raise Need(key, distf(label))

    def coin(self, label, dist):
        key = ('#' + self.node, label)
        if key in self.assign:
            return self.assign[key]
        raise Need(key, dist)


def run_once(g, fns, assign, override):
    vals = {}
    for v in g.nodes:
        vals[v] = override[v] if v in override else fns[v](Ctx(g, v, assign, vals))
    return vals


def law(g, fns, fixed=None, override=None, project=None):
    out = defaultdict(Fr)
    stack = [(dict(fixed or {}), ONE)]
    override = override or {}
    while stack:
        assign, w = stack.pop()
        try:
            vals = run_once(g, fns, assign, override)
        except Need as e:
            d = e.dist
            check(sum(d.values()) == 1 and all(x >= 0 for x in d.values()), f'bad law at {e.key}')
            for val, pv in d.items():
                if pv > 0:
                    a2 = dict(assign)
                    a2[e.key] = val
                    stack.append((a2, w * pv))
            continue
        key = tuple(vals[v] for v in g.nodes) if project is None else project(vals)
        out[key] += w
    check(sum(out.values()) == 1, 'law mass')
    return dict(out)


def full_assignments(g, names):
    parts = []
    for name in names:
        _, distf, labels = g.roots[name]
        for lab in labels:
            parts.append([((name, lab), val, pv) for val, pv in distf(lab).items() if pv > 0])
    for combo in itertools.product(*parts):
        yield prod((c[2] for c in combo), start=ONE), {c[0]: c[1] for c in combo}


def tv(p, q):
    return sum((abs(p.get(k, ZERO) - q.get(k, ZERO)) for k in set(p) | set(q)), ZERO) / 2


def same_law(p, q, msg):
    check(tv(p, q) == 0, msg + f' (TV={tv(p, q)})')


def normalize(d):
    s = sum(d.values(), ZERO)
    check(s > 0, 'normalize zero')
    return {k: Fr(v) / s for k, v in d.items() if v}


def rand_dist(rng, keys, zero_prob=0.0, den=12):
    w = {k: (0 if rng.random() < zero_prob else rng.randint(1, den)) for k in keys}
    if not any(w.values()):
        w[rng.choice(list(keys))] = 1
    return normalize(w)


def graph_nodes(m):
    nodes = ['A', 'B'] + [f'T{i}' for i in range(1, m + 1)]
    parents = {'A': (), 'B': ('A',)}
    for i in range(1, m + 1):
        parents[f'T{i}'] = ('B',) + tuple(f'T{j}' for j in range(1, i))
    return nodes, parents


def as_abt(joint):
    """engine output (a,b,t1..tm) -> {(a,b,t-tuple): p}"""
    return {(k[0], k[1], tuple(k[2:])): v for k, v in joint.items()}


def a_side_reach(g):
    return max((len([v for v in inc if v.startswith('T')]) for inc, _, _ in g.roots.values() if 'A' in inc), default=0)


def assert_no_AB_root(g):
    for name, (inc, _, _) in g.roots.items():
        check(not ('A' in inc and 'B' in inc), f'root {name} hits A and B')


# ------------------------------------------------- S1: binary saturation ----

def word_space(alph, k):
    return list(itertools.product(*alph[:k]))


def build_binary(m, target, Balph, Talph, h_choice=None, null_rule='uniform', mutate=None, rng=None):
    """Report 93 binary-saturation construction in N_1 for |supp A| <= 2.
    target: {(a,b,t): p}.  Returns (graph, fns, info)."""
    nodes, parents = graph_nodes(m)
    pA = defaultdict(Fr)
    for (a, b, t), v in target.items():
        pA[a] += v
    pos = sorted(a for a in pA if pA[a] > 0)
    check(1 <= len(pos) <= 2, 'binary lemma needs <= 2 positive A symbols')
    cond = defaultdict(Fr)  # P(b,t | a)
    for (a, b, t), v in target.items():
        if v:
            cond[(a, b, t)] += v / pA[a]
    mu = {a: defaultdict(Fr) for a in pos}
    for (a, b, t), v in cond.items():
        mu[a][b] += v
    roots = {}
    fns = {}
    info = {}

    def chain_coin(ctx, i, a, b, prefix):
        # conditional law of t_i given (a,b,prefix) under target
        num = defaultdict(Fr)
        for (aa, bb, t), v in cond.items():
            if aa == a and bb == b and t[:i - 1] == prefix:
                num[t[i - 1]] += v
        return ctx.coin(('t', i, a, b, prefix), normalize(num))

    if len(pos) == 1:
        a0 = pos[0]
        info['case'] = 'single'
        fns['A'] = lambda ctx: a0
        fns['B'] = lambda ctx: ctx.coin('b', dict(mu[ctx.obs('A')]))
        for i in range(1, m + 1):
            def Ti(ctx, i=i):
                b = ctx.obs('B')
                pre = tuple(ctx.obs(f'T{j}') for j in range(1, i))
                return chain_coin(ctx, i, a0, b, pre)
            fns[f'T{i}'] = Ti
        return Graph(nodes, parents, roots), fns, info

    a0, a1 = pos
    heavy = [b for b in Balph if mu[a0][b] + mu[a1][b] >= 1]
    if mutate == 'force_light':
        heavy = []
    if heavy and mutate != 'force_heavy_bad':
        h = heavy[0] if h_choice is None else h_choice
        check(h in heavy, 'chosen h not heavy')
    elif mutate == 'force_heavy_bad':
        h = min(Balph, key=lambda b: -(mu[a0][b] + mu[a1][b]))
    else:
        h = None
    if h is not None:
        info['case'] = 'heavy'
        info['h'] = h
        cells = sorted({(b, t) for (a, b, t) in cond if b != h})
        u = {a: {c: cond.get((a,) + c, ZERO) for c in cells} for a in pos}
        if mutate == 'min_envelope':
            e = {c: min(u[a0][c], u[a1][c]) for c in cells}
        else:
            e = {c: max(u[a0][c], u[a1][c]) for c in cells}
        e = {c: v for c, v in e.items() if v > 0}
        tot = sum(e.values(), ZERO)
        info['envelope'] = tot
        check(tot <= 1, 'envelope exceeds one')
        prop = dict(e)
        if tot < 1:
            prop['dummy'] = 1 - tot
        roots['X'] = (frozenset(['B'] + [f'T{i}' for i in range(1, m + 1)]), lambda lab: prop, ['prop'])
        words = word_space(Talph, m)
        # baseline J_a and L(a,t)=p_a J_a(t)
        J = {}
        for a in pos:
            if mu[a][h] > 0:
                J[a] = {t: cond.get((a, h, t), ZERO) / mu[a][h] for t in words}
            else:
                J[a] = {t: (ONE if t == words[-1] else ZERO) for t in words} if rng is None else rand_dist(rng, words)
        if mutate == 'selected_baseline':
            Lw = {(a, t): pA[a] * mu[a][h] * J[a].get(t, ZERO) for a in pos for t in words}
            s = sum(Lw.values())
            Lw = {k: v / s for k, v in Lw.items()}
        else:
            Lw = {(a, t): pA[a] * J[a].get(t, ZERO) for a in pos for t in words}
        M = defaultdict(Fr)
        for (a, t), v in Lw.items():
            M[t] += v
        for i in range(1, m + 1):
            prefixes = word_space(Talph, i - 1)

            def distf(v, i=i):
                num = defaultdict(Fr)
                for t, w in M.items():
                    if t[:i - 1] == v and w > 0:
                        num[t[i - 1]] += w
                if not num:  # null prefix: any distribution
                    if null_rule == 'uniform':
                        return {x: Fr(1, len(Talph[i - 1])) for x in Talph[i - 1]}
                    return {Talph[i - 1][0]: ONE}
                return normalize(num)
            roots[f'R{i}'] = (frozenset(['A', f'T{i}']), distf, prefixes)

        def fA(ctx):
            t0 = ()
            for i in range(1, m + 1):
                t0 += (ctx.root(f'R{i}', t0),)
            check(M[t0] > 0, 'baseline reached a null word')
            return ctx.coin(('a', t0), normalize({a: Lw[(a, t0)] for a in pos}))
        fns['A'] = fA

        def fB(ctx):
            a = ctx.obs('A')
            c = ctx.root('X', 'prop')
            if c == 'dummy':
                return h
            acc = u[a][c] / e[c]
            check(0 <= acc <= 1, 'acceptance outside [0,1]')
            return c[0] if ctx.coin('acc', {1: acc, 0: 1 - acc}) else h
        fns['B'] = fB
        for i in range(1, m + 1):
            def Ti(ctx, i=i):
                b = ctx.obs('B')
                if b != h:
                    c = ctx.root('X', 'prop')
                    # c == 'dummy' with b != h happens only under an intervention on B
                    return Talph[i - 1][0] if c == 'dummy' else c[1][i - 1]
                pre = tuple(ctx.obs(f'T{j}') for j in range(1, i))
                if mutate == 'fresh_baseline':
                    num = defaultdict(Fr)
                    for t, w in M.items():
                        if t[:i - 1] == pre and w:
                            num[t[i - 1]] += w
                    return ctx.coin(('fresh', pre), normalize(num) if num else {Talph[i - 1][0]: ONE})
                return ctx.root(f'R{i}', pre)
            fns[f'T{i}'] = Ti
        return Graph(nodes, parents, roots), fns, info

    # light case
    info['case'] = 'light'
    pairs = derange_coupling(mu[a0], mu[a1], Balph, product_only=(mutate == 'product_coupling'))
    info['coupling'] = pairs
    roots['X'] = (frozenset(['B'] + [f'T{i}' for i in range(1, m + 1)]), lambda lab: pairs, ['pair'])
    fns['A'] = lambda ctx: ctx.coin('a', {a0: pA[a0], a1: pA[a1]})

    def fB(ctx):
        a = ctx.obs('A')
        b0, b1 = ctx.root('X', 'pair')
        return b0 if a == a0 else b1
    fns['B'] = fB
    for i in range(1, m + 1):
        def Ti(ctx, i=i):
            b = ctx.obs('B')
            b0, b1 = ctx.root('X', 'pair')
            a = a0 if b0 == b else a1  # first match: unique only for a derangement
            pre = tuple(ctx.obs(f'T{j}') for j in range(1, i))
            return chain_coin(ctx, i, a, b, pre)
        fns[f'T{i}'] = Ti
    return Graph(nodes, parents, roots), fns, info


def derange_coupling(mu0, mu1, Balph, product_only=False):
    """Coupling of mu0, mu1 with no diagonal mass, by the transfer step of the proof."""
    pi = {(i, j): mu0.get(i, ZERO) * mu1.get(j, ZERO) for i in Balph for j in Balph}
    pi = {k: v for k, v in pi.items() if v}
    if product_only:
        return pi
    steps = 0
    while True:
        diag = [b for b in Balph if pi.get((b, b), ZERO) > 0]
        if not diag:
            break
        b = diag[0]
        v = pi[(b, b)]
        outside = sum((w for (i, j), w in pi.items() if i != b and j != b), ZERO)
        check(outside == 1 - mu0.get(b, ZERO) - mu1.get(b, ZERO) + v, 'inclusion-exclusion identity')
        check(outside >= v > 0, 'off row/column mass >= diagonal mass')
        (i, j) = next(k for k, w in sorted(pi.items(), key=lambda kv: (kv[0][0] == kv[0][1], kv[0])) if k[0] != b and k[1] != b and w > 0)
        d = min(v, pi[(i, j)])
        for k, s in (((b, b), -d), ((i, j), -d), ((b, j), d), ((i, b), d)):
            pi[k] = pi.get(k, ZERO) + s
        pi = {k: w for k, w in pi.items() if w}
        steps += 1
        check(steps < 10000, 'transfer loop runaway')
    m0, m1 = defaultdict(Fr), defaultdict(Fr)
    for (i, j), w in pi.items():
        m0[i] += w
        m1[j] += w
    check(all(m0[b] == mu0.get(b, ZERO) and m1[b] == mu1.get(b, ZERO) for b in Balph), 'coupling margins')
    return pi


def rand_target(rng, m, nA, Balph, Talph, zero_prob=0.3, posA=None, den=9):
    cells = [(a, b, t) for a in range(nA) for b in Balph for t in word_space(Talph, m)]
    d = rand_dist(rng, cells, zero_prob, den)
    if posA is not None:
        d = normalize({k: v for k, v in d.items() if k[0] in posA} or {cells[0]: 1})
    return d


def biased_binary(rng, m, Balph, Talph, heavy, nA=2):
    """target with mu_0(h)+mu_1(h) on a chosen side of one."""
    words = word_space(Talph, m)
    for _ in range(500):
        tgt = {}
        pA = rand_dist(rng, range(nA))
        for a in range(nA):
            mu = rand_dist(rng, Balph, 0.2)
            for b in Balph:
                wt = rand_dist(rng, words, 0.4)
                for t, v in wt.items():
                    tgt[(a, b, t)] = pA[a] * mu.get(b, ZERO) * v
        tgt = {k: v for k, v in tgt.items() if v}
        mus = defaultdict(Fr)
        for (a, b, t), v in tgt.items():
            mus[(a, b)] += v / pA[a]
        is_heavy = any(mus[(0, b)] + mus[(1, b)] >= 1 for b in Balph)
        if is_heavy == heavy:
            return tgt
    raise CheckError('could not sample requested case')


def s1_binary(rng):
    SECTION[0] = 'S1 binary saturation'
    results = defaultdict(int)
    for m, Balph, Talph in [(2, [0, 1, 2], [[0, 1], [0, 1, 2]]), (3, [0, 1, 2, 3], [[0, 1], [0, 1], [0, 1]]), (2, [0, 1], [[0, 1, 2], [0, 1]])]:
        for heavy in (True, False):
            if not heavy and len(Balph) < 3:
                continue
            for _ in range(12 if m == 2 else 6):
                tgt = biased_binary(rng, m, Balph, Talph, heavy)
                for null_rule in ('uniform', 'point'):
                    g, fns, info = build_binary(m, tgt, Balph, Talph, null_rule=null_rule, rng=rng)
                    check(info['case'] == ('heavy' if heavy else 'light'), 'case routing')
                    check(a_side_reach(g) <= 1, 'reach > 1')
                    assert_no_AB_root(g)
                    same_law(as_abt(law(g, fns)), tgt, f'binary lemma {info["case"]} m={m}')
                    results[info['case']] += 1
    # every heavy branch choice, not just the first
    for _ in range(10):
        tgt = biased_binary(rng, 2, [0, 1, 2], [[0, 1], [0, 1]], True)
        mus = defaultdict(Fr)
        pA = defaultdict(Fr)
        for (a, b, t), v in tgt.items():
            pA[a] += v
        for (a, b, t), v in tgt.items():
            mus[(a, b)] += v / pA[a]
        for h in [0, 1, 2]:
            if mus[(0, h)] + mus[(1, h)] >= 1:
                g, fns, info = build_binary(2, tgt, [0, 1, 2], [[0, 1], [0, 1]], h_choice=h)
                same_law(as_abt(law(g, fns)), tgt, 'alternative heavy branch')
                results['heavy-alt-h'] += 1
    # edge cases
    W = [(0, 0), (0, 1), (1, 0), (1, 1)]
    Ta = [[0, 1], [0, 1]]
    edge = {}
    # (i) mu_0(h)+mu_1(h)=1 exactly, envelope sums to exactly one (disjoint off-h supports)
    edge['equality_unit_envelope'] = {(0, 0, (0, 0)): Fr(1, 2) * Fr(1, 3), (0, 1, (1, 0)): Fr(1, 2) * Fr(2, 3),
                                      (1, 0, (1, 1)): Fr(1, 2) * Fr(2, 3), (1, 2, (0, 1)): Fr(1, 2) * Fr(1, 3)}
    # (ii) mu_a(h)=0 for one a (baseline conditional undefined in that row)
    edge['mu_h_zero_row'] = {(0, 0, (0, 1)): Fr(1, 4), (0, 0, (1, 1)): Fr(1, 4), (1, 1, (0, 0)): Fr(1, 6), (1, 2, (1, 0)): Fr(1, 3)}
    # (iii) dummy-only proposal: B constant
    edge['dummy_only'] = {(0, 1, (0, 1)): Fr(1, 5), (0, 1, (1, 1)): Fr(1, 5), (1, 1, (1, 0)): Fr(3, 5)}
    # (iv) null prefixes in the baseline marginal M
    edge['null_prefixes'] = {(0, 0, (0, 0)): Fr(1, 3), (1, 0, (0, 1)): Fr(1, 3), (1, 2, (1, 1)): Fr(1, 3)}
    # (v) one positive A symbol
    edge['single_A'] = {(1, b, t): Fr(1, 12) for b in (0, 1, 2) for t in W}
    # (vi) independent switch, two symbols, biased branches (3/5, 2/5), constant 0, symbols 1,2
    edge['switch_3_5'] = {(a, 0, (a, 0)): Fr(1, 2) * Fr(3, 5) for a in (1, 2)}
    edge['switch_3_5'].update({(a, 1, (0, a)): Fr(1, 2) * Fr(2, 5) for a in (1, 2)})
    for name, tgt in edge.items():
        Ta2 = [[0, 1, 2], [0, 1, 2]] if name == 'switch_3_5' else Ta
        A_vals = sorted({k[0] for k in tgt})
        for null_rule in ('uniform', 'point'):
            g, fns, info = build_binary(2, tgt, [0, 1, 2], Ta2, null_rule=null_rule)
            same_law(as_abt(law(g, fns)), tgt, f'edge {name}')
        if name == 'equality_unit_envelope':
            check(info['case'] == 'heavy' and info['envelope'] == 1, 'unit envelope case reached')
        if name == 'dummy_only':
            check(info['envelope'] == 0, 'dummy-only case reached')
        results['edge'] += 1
    # three A symbols with envelope <= 1 (remark in the proof)
    tgt3 = {(a, 0, (a % 2, 0)): Fr(1, 3) * Fr(7, 10) for a in range(3)}
    tgt3.update({(a, 1, (1, a % 2)): Fr(1, 3) * Fr(1, 10) for a in range(3)})
    tgt3.update({(a, 2, (0, 1)): Fr(1, 3) * Fr(2, 10) for a in range(3)})
    # envelope of off-h cells: max over three rows of each cell
    # Extend build_binary would refuse 3 symbols; verify the envelope arithmetic only.
    cells = {(b, t) for (a, b, t) in tgt3 if b != 0}
    env = sum(max(tgt3.get((a, b, t), ZERO) * 3 for a in range(3)) for (b, t) in cells)
    check(env <= 1, 'three-symbol envelope example')
    # mutations must be caught
    caught = 0
    muts = [('selected_baseline', True), ('fresh_baseline', True), ('min_envelope', True), ('product_coupling', False), ('force_light', True)]
    for mut, heavy in muts:
        bad = 0
        for _ in range(8):
            tgt = biased_binary(rng, 2, [0, 1, 2], [[0, 1], [0, 1, 2]], heavy)
            try:
                g, fns, info = build_binary(2, tgt, [0, 1, 2], [[0, 1], [0, 1, 2]], mutate=mut)
                out = as_abt(law(g, fns))
                if tv(out, tgt) > 0:
                    bad += 1
            except (CheckError, Violation, KeyError, StopIteration):
                bad += 1
        check(bad > 0, f'mutation {mut} not detected')
        caught += 1
    # heavy construction with a non-heavy h must fail its envelope guard
    tgt = biased_binary(rng, 2, [0, 1, 2], [[0, 1], [0, 1]], False)
    try:
        build_binary(2, tgt, [0, 1, 2], [[0, 1], [0, 1]], mutate='force_heavy_bad')
        raised = False
    except CheckError:
        raised = True
    check(raised, 'non-heavy h accepted by envelope guard')
    caught += 1
    # a receiver that tries to read another receiver's (A,T_j) table is refused
    tgt = biased_binary(rng, 2, [0, 1, 2], [[0, 1], [0, 1]], True)
    g, fns, info = build_binary(2, tgt, [0, 1, 2], [[0, 1], [0, 1]])
    fns['T2'] = lambda ctx: ctx.root('R1', ())
    try:
        law(g, fns)
        raised = False
    except Violation:
        raised = True
    check(raised, 'incidence not enforced')
    caught += 1
    return dict(results, mutations_caught=caught)


# --------------------------------------------- S2: list capacity probes ----

def probe_capacity(g, fns, m, syms, p, pi, const, I_sets, r=None, tag=''):
    """Check every intermediate claim of the integer list capacity lemma on a finite
    realization of an independent switch (or an A-dependent switch if pi is a dict a->{i:v})."""
    Aroots = [n for n, (inc, _, _) in g.roots.items() if 'A' in inc]
    Uroots = [n for n in g.roots if n not in Aroots]
    r = a_side_reach(g) if r is None else r
    Ls = list(full_assignments(g, Aroots))
    Us = list(full_assignments(g, Uroots))
    check(sum(w for w, _ in Ls) == 1 and sum(w for w, _ in Us) == 1, 'root laws')
    a_dep = isinstance(next(iter(pi.values())), dict)
    # K_A(a|l): A may read only A-side roots (engine-enforced); evaluate with an arbitrary u
    u0 = Us[0][1]
    KA = []
    for wl, l in Ls:
        d = law(g, fns, fixed={**l, **u0}, project=lambda v: v['A'])
        KA.append(d)
    # q_i(a,u): B may read only non-A roots
    l0 = Ls[0][1]
    q = []
    for wu, u in Us:
        row = {}
        for a in syms:
            d = law(g, fns, fixed={**l0, **u}, override={'A': a}, project=lambda v: v['B'])
            row[a] = d
        q.append(row)
    # B kernel independent of l (spot check)
    for wl, l in Ls[:: max(1, len(Ls) // 5)]:
        for (wu, u), row in list(zip(Us, q))[:3]:
            for a in syms:
                same_law(law(g, fns, fixed={**l, **u}, override={'A': a}, project=lambda v: v['B']), row[a], 'B reads an A-side root')
    for a in syms:
        for i in range(1, m + 1):
            target = pi[a].get(i, ZERO) if a_dep else pi[i]
            check(sum((wu * row[a].get(i, ZERO) for (wu, _), row in zip(Us, q)), ZERO) == target, 'integral of q_i(a,.) is pi_i')
    out = {}
    for i in range(1, m + 1):
        Ti = f'T{i}'
        inc_i = [n for n in Aroots if Ti in g.roots[n][0]]
        keys_i = lambda l: tuple(sorted((k, v) for k, v in l.items() if k[0] in inc_i))
        lam_i = defaultdict(Fr)
        k = defaultdict(lambda: defaultdict(Fr))
        for (wl, l), ka in zip(Ls, KA):
            x = keys_i(l)
            lam_i[x] += wl
            for a, v in ka.items():
                k[x][a] += wl * v
        for x in k:
            for a in k[x]:
                k[x][a] /= lam_i[x]
            check(sum(k[x].values()) == 1, 'k_a(x) sums to one')
        for a in syms:
            check(sum((lam_i[x] * k[x].get(a, ZERO) for x in lam_i), ZERO) == p[a], 'k_a is a version of P(A=a|L_i)')
        # decoder kernel D_i(a|x,u) with private coins, and predecessor factor F
        consts = {f'T{j}': const[j] for j in range(1, m + 1) if j != i}
        err_prefix = ZERO
        err_out = ZERO
        Dker = {}
        maxlist = 0
        for (wl, l), ka in zip(Ls, KA):
            x = keys_i(l)
            for (wu, u), row in zip(Us, q):
                ov = {'A': syms[0], 'B': i, **consts}
                dk = (x, tuple(sorted(u.items())))
                if dk not in Dker:
                    Dker[dk] = law(g, fns, fixed={**l, **u}, override=ov, project=lambda v: v[Ti])
                    check(sum(Dker[dk].get(a, ZERO) for a in syms) <= 1, 'decoder sums <= 1 over targets')
                else:
                    if rng_spot.random() < 0.05:
                        same_law(law(g, fns, fixed={**l, **u}, override=ov, project=lambda v: v[Ti]), Dker[dk], 'decoder reads y')
                Fv = ONE
                for j in range(1, i):
                    ovj = {'A': syms[0], 'B': i, **{f'T{jj}': const[jj] for jj in range(1, j)}}
                    Fv *= law(g, fns, fixed={**l, **u}, override=ovj, project=lambda v, j=j: v[f'T{j}']).get(const[j], ZERO)
                for a in syms:
                    dm = wl * wu * ka.get(a, ZERO) * row[a].get(i, ZERO)
                    err_prefix += dm * (1 - Fv)
                    err_out += dm * Fv * (1 - Dker[dk].get(a, ZERO))
        check(err_prefix == 0 and err_out == 0, f'error integrals vanish T{i}')
        # implication and list bound
        cap = None if a_dep else floor_fr(1 / pi[i])
        lists = {}
        for x in lam_i:
            R = [a for a in syms if k[x].get(a, ZERO) > 0]
            lists[x] = R
            for (wu, u), row in zip(Us, q):
                dk = (x, tuple(sorted(u.items())))
                live = [a for a in R if row[a].get(i, ZERO) > 0]
                for a in live:
                    check(Dker[dk].get(a, ZERO) == 1, 'k_a>0 and q_i>0 imply decoder=1')
                check(len(live) <= 1, 'at most one live candidate per u')
                check(sum((row[a].get(i, ZERO) for a in R), ZERO) <= 1, 'branch probabilities over list <= 1')
            tot = sum((pi[a].get(i, ZERO) if a_dep else pi[i]) for a in R)
            check(tot <= 1, 'list mass <= 1')
            if cap is not None:
                check(len(R) <= cap, f'|R_i(x)| <= floor(1/pi_i) at T{i}')
            maxlist = max(maxlist, len(R))
        uia = {a: sum((lam_i[x] for x in lam_i if a in lists[x]), ZERO) for a in syms}
        if cap is not None:
            check(sum(uia.values()) <= cap, 'sum_a u_ia <= floor(1/pi_i)')
        for a in syms:
            check(uia[a] >= p[a], 'p_a <= u_ia')
        out[i] = (uia, maxlist, cap)
    # Finner step: p_a^r <= prod_{i in I} u_ia for every I with |I| > r
    for I in I_sets:
        for a in syms:
            check(p[a] ** r <= prod((out[i][0][a] for i in I), start=ONE), f'Finner product step I={I}')
        if not a_dep:
            s = len(I)
            caps = prod((out[i][2] for i in I), start=1)
            # certified rational bounds for sum_a p_a^(r/s) <= caps^(1/s)
            lhs_up = sum((root_up(p[a] ** r, s) for a in syms), ZERO)
            rhs_lo = root_down(Fr(caps), s)
            if lhs_up <= rhs_lo:
                check(True)
            else:  # near-equality: square-free exact fallback for uniform p
                n = len(syms)
                check(all(p[a] == Fr(1, n) for a in syms) and n ** (s - r) <= caps, 'general-p list inequality')
    return out


rng_spot = random.Random(96)


def iroot_floor(N, k):
    lo, hi = 0, 1
    while hi ** k <= N:
        hi *= 2
    while lo < hi - 1:
        mid = (lo + hi) // 2
        if mid ** k <= N:
            lo = mid
        else:
            hi = mid
    return lo


def root_up(x, k, digits=30):
    # rational q >= x^(1/k)
    S = 10 ** digits
    N = x.numerator * S ** k
    v = iroot_floor(N // x.denominator + 1, k) + 1
    q = Fr(v, S)
    check(q ** k >= x, 'root_up')
    return q


def root_down(x, k, digits=30):
    S = 10 ** digits
    v = iroot_floor(x.numerator * S ** k // x.denominator, k)
    q = Fr(v, S)
    check(q ** k <= x, 'root_down')
    return q


def finner_random(rng, trials=300):
    for _ in range(trials):
        K = rng.randint(2, 4)          # coordinates
        sizes = [rng.randint(1, 3) for _ in range(K)]
        laws = [rand_dist(rng, range(sz), 0.0, 6) for sz in sizes]
        r = rng.randint(1, 3)
        nf = rng.randint(2, 5)
        # each coordinate in at most r functions
        supp = [set() for _ in range(nf)]
        for c in range(K):
            for f in rng.sample(range(nf), min(r, nf, rng.randint(0, r))):
                supp[f].add(c)
        supp = [sorted(s) for s in supp]
        indicator = rng.random() < 0.5
        tabs = []
        for s in supp:
            dom = list(itertools.product(*[range(sizes[c]) for c in s]))
            tabs.append({x: (Fr(rng.randint(0, 1)) if indicator else Fr(rng.randint(0, 5), rng.randint(1, 5))) for x in dom})
        Epr = ZERO
        Er = [ZERO] * nf
        for w in itertools.product(*[range(sz) for sz in sizes]):
            pw = prod((laws[c].get(w[c], ZERO) for c in range(K)), start=ONE)
            vals = [tabs[f][tuple(w[c] for c in supp[f])] for f in range(nf)]
            Epr += pw * prod(vals, start=ONE)
            for f in range(nf):
                Er[f] += pw * vals[f] ** r
        check(Epr ** r <= prod(Er, start=ONE), 'Finner inequality (exact, r-th power form)')


# ------------------------------------------------ S4 (built early): radix ---

def radices(pi_ordered):
    s = [sum(pi_ordered[i:], ZERO) for i in range(len(pi_ordered))]
    d = [floor_fr(s[i] / pi_ordered[i]) for i in range(len(pi_ordered))]
    return s, d


def build_mixed_radix(pi, order, p, const=0, mutate=None):
    """pi: {receiver: prob}; order: receivers in trial order; p: {symbol: mass} (symbols != const)."""
    m = len(order)
    nodes, parents = graph_nodes(m)
    pis = [pi[j] for j in order]
    s, d = radices(pis)
    if mutate == 'descending_overfill':
        d_use = d
    else:
        d_use = d
    syms = sorted(p)
    words = list(itertools.product(*[range(x) for x in d_use]))
    check(len(syms) <= len(words), 'too many symbols for capacity')
    enc = {a: words[k] for k, a in enumerate(syms)}
    dec = {w: a for a, w in enc.items()}
    wl = defaultdict(Fr)
    for a, v in p.items():
        wl[enc[a]] += v
    roots = {}
    for k in range(m):
        prefixes = list(itertools.product(*[range(x) for x in d_use[:k]]))

        def distf(v, k=k):
            num = defaultdict(Fr)
            for w, mass in wl.items():
                if w[:k] == v and mass:
                    num[w[k]] += mass
            return normalize(num) if num else {x: Fr(1, d_use[k]) for x in range(d_use[k])}
        inc = frozenset(['A'] + [f'T{j}' for j in range(1, m + 1) if j != order[k]])
        roots[f'D{k}'] = (inc, distf, prefixes)
    for k, j in enumerate(order):
        roots[f'P{j}'] = (frozenset(['B', f'T{j}']), (lambda lab, k=k: {x: Fr(1, d_use[k]) for x in range(d_use[k])}), ['v'])
    alpha = [d_use[k] * pis[k] / s[k] for k in range(m)]
    if mutate == 'alpha_no_d':
        alpha = [pis[k] / s[k] for k in range(m)]
    for a_ in alpha:
        check(0 < a_ <= 1, 'acceptance probability in (0,1]')
    fns = {}

    def fA(ctx):
        w = ()
        for k in range(m):
            w += (ctx.root(f'D{k}', w),)
        check(w in dec, 'unused word generated')
        return dec[w]
    fns['A'] = fA

    def fB(ctx):
        w = enc[ctx.obs('A')]
        for k, j in enumerate(order):
            v = ctx.root(f'P{j}', 'v')
            if v == w[k] or mutate == 'ignore_match':
                if ctx.coin(('acc', k), {1: alpha[k], 0: 1 - alpha[k]}):
                    return j
        if mutate == 'alpha_no_d':
            return order[-1]
        raise CheckError('word fell through all branches')
    fns['B'] = fB
    pos = {j: k for k, j in enumerate(order)}
    for j in range(1, m + 1):
        def Tj(ctx, j=j):
            if ctx.obs('B') != j:
                return const
            k = pos[j]
            w = ()
            for kk in range(m):
                if kk == k:
                    if mutate == 'read_own_table':
                        w += (ctx.root(f'D{kk}', w),)
                    elif mutate == 'guess_digit':
                        w += (0,)
                    else:
                        w += (ctx.root(f'P{j}', 'v'),)
                else:
                    w += (ctx.root(f'D{kk}', w),)
            return dec.get(w, const)
        fns[f'T{j}'] = Tj
    return Graph(nodes, parents, roots), fns, d_use


def switch_law(m, p, pi, const=0):
    out = {}
    for a, pa in p.items():
        for i in range(1, m + 1):
            v = pa * (pi[a][i] if isinstance(pi.get(a, None), dict) else pi[i])
            if v:
                out[(a, i) + tuple(a if j == i else const for j in range(1, m + 1))] = v
    return out


def s2_capacity(rng):
    SECTION[0] = 'S2 list capacity'
    finner_random(rng, 300)
    stats = {}
    # (a) binary-lemma realization of a two-symbol switch with pi=(3/5,2/5): caps (1,2)
    m = 2
    p = {1: Fr(1, 2), 2: Fr(1, 2)}
    pi = {1: Fr(3, 5), 2: Fr(2, 5)}
    tgt = as_abt(switch_law(m, p, pi))
    g, fns, info = build_binary(m, tgt, [1, 2], [[0, 1, 2], [0, 1, 2]], null_rule='uniform')
    same_law(as_abt(law(g, fns)), tgt, 'binary realization of biased 2-switch')
    out = probe_capacity(g, fns, m, [1, 2], p, pi, {1: 0, 2: 0}, [(1, 2)], r=1, tag='bin35')
    check(out[1][1] == 1 and out[2][1] == 2, 'lists (1,2) at pi=(3/5,2/5)')
    stats['binary 2-switch (3/5,2/5) lists'] = (out[1][1], out[2][1])
    # (b) same with a nonuniform p and m=3, light case (pi uniform 1/3)
    m = 3
    p = {1: Fr(1, 3), 2: Fr(2, 3)}
    pi = {1: Fr(1, 3), 2: Fr(1, 3), 3: Fr(1, 3)}
    tgt = as_abt(switch_law(m, p, pi))
    g, fns, info = build_binary(m, tgt, [1, 2, 3], [[0, 1, 2]] * 3)
    check(info['case'] == 'light', 'light case for uniform thirds')
    same_law(as_abt(law(g, fns)), tgt, 'light realization of 2-switch at m=3')
    probe_capacity(g, fns, m, [1, 2], p, pi, {1: 0, 2: 0, 3: 0}, [(1, 2), (1, 3), (2, 3), (1, 2, 3)], r=1)
    # (c) mixed-radix realizations, incl. nontrivial acceptance coins and a stochastic decoder off-support
    cases = [
        ({1: Fr(1, 3), 2: Fr(1, 3), 3: Fr(1, 3)}, [1, 2, 3]),
        ({1: Fr(3, 10), 2: Fr(7, 20), 3: Fr(7, 20)}, [1, 2, 3]),
        ({1: Fr(1, 2), 2: Fr(1, 3), 3: Fr(1, 6)}, [3, 2, 1]),
        ({1: Fr(2, 5), 2: Fr(1, 4), 3: Fr(7, 20)}, [2, 3, 1]),
    ]
    for pi, order in cases:
        _, d = radices([pi[j] for j in order])
        n = prod(d)
        p = rand_dist(rng, range(1, n + 1), 0.0, 9)
        g, fns, _ = build_mixed_radix(pi, order, p)
        # add a private-coin decoder branch on an unreachable configuration
        base = fns['T1']

        def noisyT1(ctx, base=base):
            if ctx.obs('B') == 1:
                return base(ctx)
            return ctx.coin('junk', {0: Fr(1, 2), 1: Fr(1, 2)}) * 0
        fns['T1'] = noisyT1
        same_law(law(g, fns), switch_law(3, p, pi), f'mixed radix law pi={pi}')
        out = probe_capacity(g, fns, 3, list(range(1, n + 1)), p, pi, {1: 0, 2: 0, 3: 0}, [(1, 2, 3)], r=2)
        stats[f'mixed radix pi={tuple(str(pi[j]) for j in (1, 2, 3))} n={n} maxlists'] = tuple(out[i][1] for i in (1, 2, 3))
    # (d) Theorem 11's shared-X endpoint at m=2 (n=4, pi=1/2): lists of size 2 = floor(1/pi)
    m = 2
    nodes, parents = graph_nodes(m)
    roots = {'L1': (frozenset(['A', 'T2']), lambda lab: {0: Fr(1, 2), 1: Fr(1, 2)}, ['v']),
             'L2': (frozenset(['A', 'T1']), lambda lab: {0: Fr(1, 2), 1: Fr(1, 2)}, ['v']),
             'X': (frozenset(['B', 'T1', 'T2']), lambda lab: {0: Fr(1, 2), 1: Fr(1, 2)}, ['v'])}
    fns = {'A': lambda c: 1 + 2 * c.root('L1', 'v') + c.root('L2', 'v'),
           'B': lambda c: 1 + ((c.root('X', 'v') + (c.obs('A') - 1) // 2 + (c.obs('A') - 1) % 2) % 2)}

    def T1(c):
        if c.obs('B') != 1:
            return 0
        l2 = c.root('L2', 'v')
        l1 = (c.obs('B') - 1 - c.root('X', 'v') - l2) % 2
        return 1 + 2 * l1 + l2

    def T2(c):
        if c.obs('B') != 2:
            return 0
        l1 = c.root('L1', 'v')
        l2 = (c.obs('B') - 1 - c.root('X', 'v') - l1) % 2
        return 1 + 2 * l1 + l2
    fns['T1'], fns['T2'] = T1, T2
    g = Graph(nodes, parents, roots)
    p = {a: Fr(1, 4) for a in range(1, 5)}
    pi = {1: Fr(1, 2), 2: Fr(1, 2)}
    same_law(law(g, fns), switch_law(2, p, pi), 'Theorem 11 endpoint m=2')
    out = probe_capacity(g, fns, 2, [1, 2, 3, 4], p, pi, {1: 0, 2: 0}, [(1, 2)], r=1)
    check(out[1][1] == 2 and out[2][1] == 2, 'endpoint lists saturate floor(1/pi)')
    stats['Thm11 endpoint m=2 lists'] = (out[1][1], out[2][1])
    return stats


# ------------------------------------------------------ S3: Theorem 16 ------

def column(t):
    return ((1 - t) ** 2, 2 * t * (1 - t), t ** 2)


def column1(t):
    return (1 - t, t)


def solve_exact(A, b):
    """Solve square system exactly; return None if singular."""
    n = len(A)
    M = [list(map(Fr, row)) + [Fr(bb)] for row, bb in zip(A, b)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def max_mismatch_lp(rates, s, colf):
    """max sum_{a!=s} lam_a s.t. sum lam_a col(t_a) = col(t_s), lam>=0, by vertex enumeration."""
    n = len(rates)
    target = colf(rates[s])
    k = len(target)  # rows; sum-to-one is implied by column sums
    best = ZERO
    for size in range(1, k + 1):
        for S in itertools.combinations(range(n), size):
            # least squares not needed: pick `size` independent rows
            for rows in itertools.combinations(range(k), size):
                A = [[colf(rates[a])[r] for a in S] for r in rows]
                sol = solve_exact(A, [target[r] for r in rows])
                if sol is None or any(x < 0 for x in sol):
                    continue
                ok = all(sum(sol[q] * colf(rates[a])[r] for q, a in enumerate(S)) == target[r] for r in range(k))
                if ok:
                    best = max(best, sum((sol[q] for q, a in enumerate(S) if a != s), ZERO))
    return best


def endpoint_lift(Q, rates_bin, zs):
    """binary channel: Q[(h,z)]; return fine law on (state, z) with <=2 states."""
    lo = min(rates_bin, key=lambda a: rates_bin[a])
    hi = max(rates_bin, key=lambda a: rates_bin[a])
    l, u = rates_bin[lo], rates_bin[hi]
    P = defaultdict(Fr)
    for z in zs:
        pz = Q.get((0, z), ZERO) + Q.get((1, z), ZERO)
        if pz == 0:
            continue
        if l == u:
            P[(lo, z)] += pz
            continue
        q1 = Q.get((1, z), ZERO) / pz
        check(l <= q1 <= u, 'measured rate inside [l,u]')
        P[(hi, z)] += pz * (q1 - l) / (u - l)
        P[(lo, z)] += pz * (u - q1) / (u - l)
    return {k: v for k, v in P.items() if v}


def image(P, chan):
    Q = defaultdict(Fr)
    for (a, z), v in P.items():
        for h, c in enumerate(chan[a]):
            if c:
                Q[(h, z)] += v * c
    return dict(Q)


def s3_theorem16(rng):
    SECTION[0] = 'S3 Theorem 16'
    stats = defaultdict(int)
    # (a) binary endpoint lift for random fine laws and random binary channels, realized on N_1
    for trial in range(40):
        m = 2 if trial % 2 == 0 else 3
        Balph = [0, 1, 2] if m == 2 else [0, 1]
        Talph = [[0, 1], [0, 1, 2]] if m == 2 else [[0, 1]] * 3
        nA = rng.randint(2, 5)
        zs = [(b,) + t for b in Balph for t in word_space(Talph, m)]
        P = rand_dist(rng, [(a, z) for a in range(nA) for z in zs], 0.5, 9)
        kind = trial % 4
        if kind == 0:   # deterministic binning
            rb = {a: Fr(rng.randint(0, 1)) for a in range(nA)}
        elif kind == 1:  # all equal rates
            rb = {a: Fr(1, 3) for a in range(nA)}
        else:
            rb = {a: Fr(rng.randint(0, 6), 6) for a in range(nA)}
        chan = {a: column1(rb[a]) for a in range(nA)}
        Q = image(P, chan)
        lift = endpoint_lift(Q, rb, zs)
        check(len({a for a, _ in lift}) <= 2, 'lift uses <= 2 states')
        same_law(image(lift, chan), Q, 'binary endpoint lift reproduces Q')
        tgt = {(a, z[0], z[1:]): v for (a, z), v in lift.items()}
        g, fns, info = build_binary(m, tgt, Balph, Talph)
        same_law(as_abt(law(g, fns)), tgt, 'lift realized in N_1')
        stats['binary endpoint lifts realized'] += 1
    # deterministic two-bin: any measured table (not just images) is realizable
    for _ in range(10):
        zs = [(b, c, d) for b in (0, 1) for c in (0, 1) for d in (0, 1)]
        Qany = rand_dist(rng, [(h, z) for h in (0, 1) for z in zs], 0.3)
        lift = {(('rep', h), z): v for (h, z), v in Qany.items()}
        chan = {('rep', 0): (ONE, ZERO), ('rep', 1): (ZERO, ONE)}
        same_law(image(lift, chan), Qany, 'two-bin representative lift')
        stats['two-bin arbitrary tables'] += 1
    # (b) two-read count: LP uniqueness by exact vertex enumeration, and one read fails
    for n in (3, 4, 5, 6):
        for _ in range(4):
            rates = sorted(rng.sample([Fr(k, 13) for k in range(1, 13)], n))
            for s in range(n):
                check(max_mismatch_lp(rates, s, column) == 0, 'two-read column is an exposed point')
                one = max_mismatch_lp(rates, s, column1)
                if 0 < s < n - 1:
                    check(one > 0, 'one read leaves interior column unidentified')
                else:
                    check(one == 0, 'one read pins an extreme rate')
                stats['LP columns'] += 1
    # (c) score identity, range, sharpness
    for _ in range(200):
        n = rng.randint(2, 6)
        rates = rng.sample([Fr(k, 17) for k in range(1, 17)], n)
        g = min(abs(x - y) for x, y in itertools.combinations(rates, 2))
        for s in range(n):
            ts = rates[s]
            w = (ts ** 2, -ts * (1 - ts), (1 - ts) ** 2)
            check(min(w) >= Fr(-1, 4) and max(w) <= 1, 'score range')
            for a in range(n):
                mean = sum(c * x for c, x in zip(column(rates[a]), w))
                check(mean == (rates[a] - ts) ** 2, 'score conditional mean')
                check((a == s) == (mean == 0), 'score exposes column')
            # sharpness: mass b on nearest symbol at distance g
            near = [a for a in range(n) if abs(rates[a] - ts) == g]
            if near:
                b = Fr(rng.randint(1, 9), 10)
                lhs = g ** 2 * b
                rhs = b * (rates[near[0]] - ts) ** 2
                check(lhs == rhs, 'g^2 coefficient attained')
    # (d) TV transfer on perturbations of a fine switch; m=2 uniform switch with n=5 (m^m+1)
    for (n, piv, rates) in [(5, (Fr(1, 2), Fr(1, 2)), [Fr(k, 6) for k in range(1, 6)]),
                            (3, (Fr(3, 5), Fr(2, 5)), [Fr(1, 4), Fr(1, 2), Fr(3, 4)])]:
        syms = list(range(1, n + 1))
        t = dict(zip(syms, rates))
        g = min(abs(x - y) for x, y in itertools.combinations(rates, 2))
        Pstar = {}
        for a in syms:
            Pstar[(a, (1, a, 0))] = Fr(1, n) * piv[0]
            Pstar[(a, (2, 0, a))] = Fr(1, n) * piv[1]
        zs = sorted({z for (_, z) in Pstar} | {(1, 0, 0), (2, 1, 2), (1, 3, 0)})
        default = syms[0]

        def S(z):
            b, c, d = z
            v = c if b == 1 else d
            other = d if b == 1 else c
            return v if (v in t and other == 0) else default
        chan = {a: column(t[a]) for a in syms}
        Qstar = image(Pstar, chan)
        worst = ZERO
        for trial in range(250):
            eps = Fr(rng.randint(1, 20), 100)
            R = rand_dist(rng, [(a, z) for a in syms for z in zs], 0.6)
            if trial % 3 == 0:  # adversarial: split S-mass between neighbours (one-read-invisible)
                z = rng.choice([z for (_, z) in Pstar])
                s0 = S(z)
                k = syms.index(s0)
                if 0 < k < n - 1:
                    R = {(syms[k - 1], z): Fr(1, 2), (syms[k + 1], z): Fr(1, 2), }
                    R = {**{kk: -v for kk, v in {(s0, z): ONE}.items()}, **R}
                    P = dict(Pstar)
                    for kk, v in R.items():
                        P[kk] = P.get(kk, ZERO) + eps * Pstar[(s0, z)] * v
                    P = {kk: v for kk, v in P.items() if v}
                else:
                    continue
            else:
                P = defaultdict(Fr)
                for kk, v in Pstar.items():
                    P[kk] += (1 - eps) * v
                for kk, v in R.items():
                    P[kk] += eps * v
                P = dict(P)
            check(all(v >= 0 for v in P.values()) and sum(P.values()) == 1, 'perturbed law')
            Q = image(P, chan)
            v = tv(Q, Qstar)
            Ew = ZERO
            for (h, z), mass in Q.items():
                ts = t[S(z)]
                Ew += mass * (ts ** 2, -ts * (1 - ts), (1 - ts) ** 2)[h]
            exact = sum((mass * (t[a] - t[S(z)]) ** 2 for (a, z), mass in P.items()), ZERO)
            check(Ew == exact, 'E_Q w_S(H) = E_P (t_A - t_S)^2')
            mis = sum((mass for (a, z), mass in P.items() if a != S(z)), ZERO)
            check(g ** 2 * mis <= Ew, 'mismatch bound')
            check(Ew <= Fr(5, 4) * v, 'score transfer 5v/4')
            tvP = tv(P, Pstar)
            check(tvP <= (1 + Fr(5, 4) / g ** 2) * v, 'TV transfer bound')
            if v:
                worst = max(worst, tvP / v)
            stats['TV perturbations'] += 1
        stats[f'TV worst ratio n={n}'] = f'{float(worst):.2f} vs bound {float(1 + Fr(5, 4) / g ** 2):.2f}'
    # (e) known marginal: one bit pins the lift when p is prescribed; not otherwise
    rates = [Fr(1, 5), Fr(2, 5), Fr(3, 5), Fr(4, 5)]
    n = 4
    p = {a: Fr(1, 4) for a in range(n)}
    piv = (Fr(1, 2), Fr(1, 2))
    Pstar = {(a, (b, a)): p[a] * piv[b] for a in range(n) for b in (0, 1)}
    chan1 = {a: column1(rates[a]) for a in range(n)}
    Q1 = image(Pstar, chan1)
    # one-bit-equivalent lift: split mass at S=1 (rate 2/5) between rates 1/5 and 3/5
    z = (0, 1)
    alt = dict(Pstar)
    alt[(1, z)] = ZERO
    alt[(0, z)] = alt.get((0, z), ZERO) + Pstar[(1, z)] / 2
    alt[(2, z)] = alt.get((2, z), ZERO) + Pstar[(1, z)] / 2
    alt = {k: v for k, v in alt.items() if v}
    same_law(image(alt, chan1), Q1, 'one-bit lift ambiguity')
    pa = defaultdict(Fr)
    for (a, _), v in alt.items():
        pa[a] += v
    check(any(pa[a] != p[a] for a in range(n)), 'ambiguous one-bit lift changes the fine marginal')
    for _ in range(100):  # random one-bit-consistent lifts: identity E(t_A-t_S)^2 = E t_A^2 - E t_S^2
        L = defaultdict(Fr)
        for (a, zz), v in Pstar.items():
            s0 = zz[1]
            lo = [x for x in range(n) if rates[x] < rates[s0]]
            hi = [x for x in range(n) if rates[x] > rates[s0]]
            if lo and hi and rng.random() < 0.6:
                x, y = rng.choice(lo), rng.choice(hi)
                lam = Fr(rng.randint(0, 6), 6)
                # mixture of x,y with mean rate t_s0, weight mu on the pair
                wy = (rates[s0] - rates[x]) / (rates[y] - rates[x])
                L[(x, zz)] += v * lam * (1 - wy)
                L[(y, zz)] += v * lam * wy
                L[(s0, zz)] += v * (1 - lam)
            else:
                L[(s0, zz)] += v
        L = {k: v for k, v in L.items() if v}
        same_law(image(L, chan1), Q1, 'random one-bit-consistent lift')
        lhs = sum((v * (rates[a] - rates[zz[1]]) ** 2 for (a, zz), v in L.items()), ZERO)
        rhs = sum((v * rates[a] ** 2 for (a, zz), v in L.items()), ZERO) - sum((v * rates[zz[1]] ** 2 for (a, zz), v in L.items()), ZERO)
        check(lhs == rhs, 'known-marginal square identity')
        pa = defaultdict(Fr)
        for (a, _), v in L.items():
            pa[a] += v
        if all(pa[a] == p[a] for a in range(n)):
            check(lhs == 0 and tv(L, Pstar) == 0, 'prescribed marginal pins the lift')
            stats['known-marginal pinned lifts'] += 1
        else:
            check(lhs > 0, 'off-marginal lifts have positive square')
    # (f) flips and quadratic sensitivity
    for _ in range(100):
        tt = Fr(rng.randint(0, 20), 20)
        eta = Fr(rng.randint(0, 10), 20)
        flip = lambda x: (1 - eta) * x + eta * (1 - x)
        # two independent flipped bits -> count law equals column(eta + (1-2eta) t)
        b1 = flip(tt)
        cnt = ((1 - b1) ** 2, 2 * b1 * (1 - b1), b1 ** 2)
        check(cnt == column(eta + (1 - 2 * eta) * tt), 'flip composition')
        t2 = Fr(rng.randint(0, 20), 20)
        check((flip(tt) - flip(t2)) ** 2 == (1 - 2 * eta) ** 2 * (tt - t2) ** 2, 'flip gap')
        gg = Fr(rng.randint(1, 5), 20)
        if gg <= tt <= 1 - gg:
            diff = tuple((x + y) / 2 - z for x, y, z in zip(column(tt - gg), column(tt + gg), column(tt)))
            check(diff == (gg ** 2, -2 * gg ** 2, gg ** 2), 'quadratic sensitivity vector')
            check(sum(abs(x) for x in diff) / 2 == 2 * gg ** 2, 'quadratic sensitivity TV')
    # (g) Table III instance numbers and capacity arithmetic
    six = switch_law(2, {a: Fr(1, 3) for a in (1, 2, 3)}, {1: Fr(3, 5), 2: Fr(2, 5)})
    check(sorted(set(six.values())) == [Fr(2, 15), Fr(1, 5)] and len(six) == 6, 'six-cell masses')
    check(floor_fr(Fr(5, 3)) * floor_fr(Fr(5, 2)) == 2 < 3, 'capacity excludes six-cell law at r=1')
    check(max_mismatch_lp([Fr(1, 4), Fr(1, 2), Fr(3, 4)], 1, column) == 0, 'six-cell two-read pin')
    # (h) k_obs witness: uniform switch n=m^m+1 violates list bound for every r<m
    for m in range(2, 7):
        n = m ** m + 1
        for r in range(1, m):
            check(n ** (m - r) > m ** m, 'k_obs witness excluded')
    return dict(stats)


# ------------------------------------------------------ S4: Theorem 17 ------

def best_list_upper(m, cap):
    """min prod k_i over integer k (sorted) with sum 1/(k_i+1) < 1 <= sum 1/k_i."""
    best = [cap + 1, None]

    def rec(prefix, pr, lo_sum):
        i = len(prefix)
        if i == m:
            hi_sum = sum(Fr(1, k) for k in prefix)
            if lo_sum < 1 <= hi_sum and pr < best[0]:
                best[0], best[1] = pr, tuple(prefix)
            return
        start = prefix[-1] if prefix else 1
        k = start
        while pr * k ** (m - i) <= best[0]:
            if lo_sum + Fr(m - i, k + 1) < 1 or True:
                if lo_sum + Fr(1, k + 1) < 1:
                    rec(prefix + [k], pr * k, lo_sum + Fr(1, k + 1))
            k += 1
    rec([], 1, ZERO)
    return best


def bias_for(ks):
    lows = [Fr(1, k + 1) for k in ks]
    slack = 1 - sum(lows)
    check(slack > 0, 'slack')
    pis = []
    rem = slack
    for k, lo in zip(ks, lows):
        room = Fr(1, k) - lo
        add = min(room, rem) if room < rem else rem
        # keep strictly above the lower end
        pis.append(lo + add)
        rem -= add
    # ensure strictly above lower ends: redistribute tiny epsilon if some got 0
    if any(x == lo for x, lo in zip(pis, lows)):
        eps = min(x - lo for x, lo in zip(pis, lows) if x > lo) / (2 * len(ks))
        donors = [i for i, (x, lo) in enumerate(zip(pis, lows)) if x > lo]
        need = [i for i, (x, lo) in enumerate(zip(pis, lows)) if x == lo]
        for i in need:
            pis[i] += eps
        pis[donors[0]] -= eps * len(need)
    check(sum(pis) == 1, 'bias sums to one')
    check(all(Fr(1, k + 1) < x <= Fr(1, k) for k, x in zip(ks, pis)), 'bias inside boxes')
    check([floor_fr(1 / x) for x in pis] == list(ks), 'bias floors')
    return pis


def s4_theorem17(rng):
    SECTION[0] = 'S4 Theorem 17'
    stats = {}
    # (a) exact laws of the simulator
    configs = [
        (3, {1: Fr(3, 10), 2: Fr(7, 20), 3: Fr(7, 20)}),
        (3, {1: Fr(1, 6), 2: Fr(1, 3), 3: Fr(1, 2)}),
        (3, {1: Fr(5, 11), 2: Fr(4, 11), 3: Fr(2, 11)}),
        (4, {1: Fr(1, 5), 2: Fr(1, 4), 3: Fr(1, 4), 4: Fr(3, 10)}),
        (4, {1: Fr(1, 4), 2: Fr(1, 4), 3: Fr(1, 4), 4: Fr(1, 4)}),
    ]
    for m, pi in configs:
        asc = sorted(pi, key=lambda j: (pi[j], j))
        for order in (asc, list(reversed(asc)), rng.sample(asc, m)):
            _, d = radices([pi[j] for j in order])
            n = prod(d)
            if m == 4 and n > 30:
                continue
            p = rand_dist(rng, range(1, n + 1), 0.0, 13)  # nonproduct masses
            g, fns, _ = build_mixed_radix(pi, order, p)
            check(a_side_reach(g) == m - 1, 'table roots reach m-1')
            assert_no_AB_root(g)
            same_law(law(g, fns), switch_law(m, p, pi), f'simulator m={m} order={order}')
            # unused words: fewer symbols than capacity
            if n > 2:
                p2 = rand_dist(rng, range(1, n), 0.0, 13)
                g2, f2, _ = build_mixed_radix(pi, order, p2)
                same_law(law(g2, f2), switch_law(m, p2, pi), 'simulator with unused words')
            stats[f'm={m} pi={tuple(str(pi[j]) for j in sorted(pi))} order={order}'] = f'radices {d}, n={n}'
    # (b) arrival induction, exact, for random biases (independent of the word)
    for _ in range(300):
        m = rng.randint(2, 7)
        raw = [rng.randint(1, 20) for _ in range(m)]
        pis = [Fr(x, sum(raw)) for x in raw]
        s, d = radices(pis)
        arrive = ONE
        for i in range(m):
            check(arrive == s[i], 'P(arrive at i | word) = s_i')
            alpha = d[i] * pis[i] / s[i]
            check(0 < alpha <= 1, 'alpha in (0,1]')
            pb = arrive * Fr(1, d[i]) * alpha
            check(pb == pis[i], 'P(B=i | word) = pi_i')
            arrive -= pb
        check(arrive == 0 and d[-1] == 1, 'no fall-through')
        asc = sorted(pis)
        _, da = radices(asc)
        check(prod(da) >= factorial(m), 'ascending radices >= m!')
        check(all(da[i] >= m - i for i in range(m)), 'd_i >= m-i+1')
    # descending can fall below m!
    _, dd = radices([Fr(1, 2), Fr(1, 3), Fr(1, 6)])
    check(prod(dd) == 2 < factorial(3), 'descending order loses capacity')
    # (c) upper-bound biases of Theorem 17
    for m in range(2, 13):
        eps = Fr(1, 2 * m * (m * m - 1))
        pis = [Fr(1, m) + eps] * (m - 1) + [Fr(1, m) - (m - 1) * eps]
        check(sum(pis) == 1, 'bias sum')
        check(all(Fr(1, m) < x < Fr(1, m - 1) for x in pis[:-1]) if m > 1 else True, 'heavy biases strictly inside')
        check(Fr(1, m + 1) < pis[-1] < Fr(1, m), 'light bias strictly inside')
        floors = [floor_fr(1 / x) for x in pis]
        check(floors == [m - 1] * (m - 1) + [m], 'reciprocal floors')
        cap = prod(floors)
        check(cap == m * (m - 1) ** (m - 1), 'cap value')
        n = cap + 1
        check(n ** (m - (m - 1)) > cap, 'one more symbol violates the list bound')
        check(factorial(m) <= cap, 'bracket ordered')
        # consistency: simulator capacity at these biases never exceeds the list cap, every order
        if m <= 7:
            for order in itertools.permutations(range(m)):
                check(prod(radices([pis[i] for i in order])[1]) <= cap, 'simulator vs list cap')
    brackets = {m: (factorial(m) + 1, m * (m - 1) ** (m - 1) + 1) for m in range(2, 9)}
    check(brackets[2] == (3, 3) and brackets[3] == (7, 13) and brackets[4] == (25, 109), 'bracket values')
    stats['brackets'] = brackets
    # (d) best upper bound available from the list lemma itself (integer program)
    improved = {}
    for m in range(2, 8):
        cap = m * (m - 1) ** (m - 1)
        best, ks = best_list_upper(m, cap)
        check(ks is not None, 'feasible vector exists')
        pis = bias_for(ks)
        check(prod(floor_fr(1 / x) for x in pis) == best, 'improved cap realized')
        check(best <= cap, 'improved cap no worse')
        if m <= 6:
            for order in itertools.permutations(range(m)):
                check(prod(radices([pis[i] for i in order])[1]) <= best, 'simulator vs improved cap')
        improved[m] = (best + 1, ks, tuple(str(x) for x in pis))
    check(improved[4][0] == 97, 'k_sw(4,3) <= 97')
    stats['list-optimal upper'] = improved
    # (e) mutations
    pi = {1: Fr(1, 5), 2: Fr(1, 4), 3: Fr(1, 4), 4: Fr(3, 10)}
    order = [1, 2, 3, 4]
    p = rand_dist(rng, range(1, 31), 0.0, 13)
    caught = 0
    for mut in ('alpha_no_d', 'read_own_table', 'guess_digit', 'ignore_match'):
        try:
            g, fns, _ = build_mixed_radix(pi, order, p, mutate=mut)
            bad = tv(law(g, fns), switch_law(4, p, pi)) > 0
        except (Violation, CheckError):
            bad = True
        check(bad, f'mutation {mut} not caught')
        caught += 1
    # descending order cannot host the ascending capacity
    try:
        build_mixed_radix({1: Fr(1, 6), 2: Fr(1, 3), 3: Fr(1, 2)}, [3, 2, 1], {a: Fr(1, 12) for a in range(1, 13)})
        raised = False
    except CheckError:
        raised = True
    check(raised, 'descending overfill accepted')
    caught += 1
    stats['mutations caught'] = caught
    return stats


# ------------------------------------------- S5: Audit-80 disposition -------

def birkhoff(Mx):
    """Exact Birkhoff decomposition of a doubly stochastic square matrix (dict of dicts)."""
    n = len(Mx)
    Mx = [row[:] for row in Mx]
    out = []
    while True:
        w = sum(Mx[0])
        if w == 0:
            break
        match = [-1] * n

        def aug(r, seen):
            for c in range(n):
                if Mx[r][c] > 0 and c not in seen:
                    seen.add(c)
                    if match[c] < 0 or aug(match[c], seen):
                        match[c] = r
                        return True
            return False
        for r in range(n):
            check(aug(r, set()), 'Hall condition failed')
        perm = [0] * n
        for c, r in enumerate(match):
            perm[r] = c
        lam = min(Mx[r][perm[r]] for r in range(n))
        for r in range(n):
            Mx[r][perm[r]] -= lam
        check(all(sum(row) == w - lam for row in Mx), 'equal row sums after subtraction')
        out.append((lam, tuple(perm)))
    check(sum(l for l, _ in out) == 1, 'Birkhoff weights sum to one')
    return out


def padding_plans(v, m):
    """v: {a: {i: prob}} rows sum to one, n rows.  Returns heavy set and plan law."""
    syms = sorted(v)
    n = len(syms)
    c = {i: sum((v[a].get(i, ZERO) for a in syms), ZERO) for i in range(1, m + 1)}
    check(sum(c.values()) == n, 'column total n')
    heavy = [i for i in c if c[i] > 1]
    check(len(heavy) < n, 'fewer than n heavy columns')
    kcopies = {i: max(1, -(-c[i].numerator // c[i].denominator)) for i in c}
    cols = [(i, k) for i in sorted(c) for k in range(kcopies[i])]
    D = len(cols)
    check(D >= n, 'D >= n')
    rows = [[v[a].get(i, ZERO) / kcopies[i] for (i, k) in cols] for a in syms]
    colsum = [sum(r[j] for r in rows) for j in range(D)]
    check(all(x <= 1 for x in colsum), 'copy-column sums <= 1')
    deficit = [1 - x for x in colsum]
    check(sum(deficit) == D - n, 'deficits sum to D-n')
    if D > n:
        rows += [[deficit[j] / (D - n) for j in range(D)] for _ in range(D - n)]
    check(all(sum(r) == 1 for r in rows) and all(sum(r[j] for r in rows) == 1 for j in range(D)), 'doubly stochastic')
    plans = defaultdict(Fr)
    for lam, perm in birkhoff(rows):
        f = tuple(cols[perm[q]][0] for q in range(n))
        for i in c:
            if i not in heavy:
                check(sum(1 for x in f if x == i) <= 1, 'light column used at most once')
        plans[f] += lam
    for qa, a in enumerate(syms):
        for i in c:
            check(sum((w for f, w in plans.items() if f[qa] == i), ZERO) == v[a].get(i, ZERO), 'plan mixture rows')
    return heavy, dict(plans)


def build_padding(v, p, m, const=0):
    syms = sorted(v)
    heavy, plans = padding_plans(v, m)
    nodes, parents = graph_nodes(m)
    roots = {'X': (frozenset(['B'] + [f'T{i}' for i in range(1, m + 1)]), lambda lab: plans, ['plan'])}
    if heavy:
        roots['H'] = (frozenset(['A'] + [f'T{i}' for i in heavy]), lambda lab: p, ['a'])
    idx = {a: q for q, a in enumerate(syms)}
    fns = {'A': (lambda c: c.root('H', 'a')) if heavy else (lambda c: c.coin('a', p)),
           'B': lambda c: c.root('X', 'plan')[idx[c.obs('A')]]}
    for i in range(1, m + 1):
        def Ti(c, i=i):
            if c.obs('B') != i:
                return const
            if i in heavy:
                return c.root('H', 'a')
            f = c.root('X', 'plan')
            hits = [a for a in syms if f[idx[a]] == i]
            # zero hits occurs only under an intervention on B; more than one never
            check(len(hits) <= 1, 'light receiver inverts a unique request')
            return hits[0] if hits else const
        fns[f'T{i}'] = Ti
    return Graph(nodes, parents, roots), fns, heavy


def build_grouped(pi, groups, p, const=0):
    m = sum(len(gp) for gp in groups)
    nodes, parents = graph_nodes(m)
    gprob = [sum((pi[i] for i in gp), ZERO) for gp in groups]
    order = sorted(range(len(groups)), key=lambda q: gprob[q])
    s, d = radices([gprob[q] for q in order])
    syms = sorted(p)
    words = list(itertools.product(*[range(x) for x in d]))
    check(len(syms) <= len(words), 'grouped capacity')
    enc = {a: words[k] for k, a in enumerate(syms)}
    dec = {w: a for a, w in enc.items()}
    wl = defaultdict(Fr)
    for a, x in p.items():
        wl[enc[a]] += x
    roots = {}
    gof = {i: q for q, gp in enumerate(groups) for i in gp}
    for k, q in enumerate(order):
        def distf(v, k=k):
            num = defaultdict(Fr)
            for w, mass in wl.items():
                if w[:k] == v and mass:
                    num[w[k]] += mass
            return normalize(num) if num else {x: Fr(1, d[k]) for x in range(d[k])}
        roots[f'D{k}'] = (frozenset(['A'] + [f'T{i}' for i in range(1, m + 1) if gof[i] != q]), distf,
                          list(itertools.product(*[range(x) for x in d[:k]])))
    roots['X'] = (frozenset(['B'] + [f'T{i}' for i in range(1, m + 1)]),
                  lambda lab: {x: Fr(1, d[lab[1]]) for x in range(d[lab[1]])}, [('V', k) for k in range(len(order))])
    posk = {q: k for k, q in enumerate(order)}

    def fA(c):
        w = ()
        for k in range(len(order)):
            w += (c.root(f'D{k}', w),)
        return dec[w]

    def fB(c):
        w = enc[c.obs('A')]
        for k, q in enumerate(order):
            if c.root('X', ('V', k)) == w[k] and c.coin(('acc', k), {1: d[k] * gprob[q] / s[k], 0: 1 - d[k] * gprob[q] / s[k]}):
                return c.coin(('mem', q), normalize({i: pi[i] for i in groups[q]}))
        raise CheckError('grouped fall-through')
    fns = {'A': fA, 'B': fB}
    for i in range(1, m + 1):
        def Ti(c, i=i):
            if c.obs('B') != i:
                return const
            kk = posk[gof[i]]
            w = ()
            for k in range(len(order)):
                w += ((c.root('X', ('V', k)),) if k == kk else (c.root(f'D{k}', w),))
            return dec[w]
        fns[f'T{i}'] = Ti
    return Graph(nodes, parents, roots), fns, d


def build_codeword(m, Q, Balph, Talph, Halph):
    """Deterministic bins h with codewords a=(h,b).  Q: {(h,b,t): p}.  Only (A,T_i) roots."""
    nodes, parents = graph_nodes(m)
    QB = defaultdict(Fr)
    for (h, b, t), x in Q.items():
        QB[b] += x
    roots = {}
    for i in range(1, m + 1):
        labs = [(b,) + v for b in Balph for v in word_space(Talph, i - 1)]

        def distf(lab, i=i):
            b, v = lab[0], lab[1:]
            num = defaultdict(Fr)
            for (h, bb, t), x in Q.items():
                if bb == b and t[:i - 1] == v and x:
                    num[t[i - 1]] += x
            return normalize(num) if num else {Talph[i - 1][0]: ONE}
        roots[f'R{i}'] = (frozenset(['A', f'T{i}']), distf, labs)

    def fA(c):
        b = c.coin('b', normalize(dict(QB)))
        t = ()
        for i in range(1, m + 1):
            t += (c.root(f'R{i}', (b,) + t),)
        hq = normalize({h: Q.get((h, b, t), ZERO) for h in Halph})
        return (c.coin(('h', b, t), hq), b)
    fns = {'A': fA, 'B': lambda c: c.obs('A')[1]}
    for i in range(1, m + 1):
        fns[f'T{i}'] = lambda c, i=i: c.root(f'R{i}', (c.obs('B'),) + tuple(c.obs(f'T{j}') for j in range(1, i)))
    return Graph(nodes, parents, roots), fns


def s5_disposition(rng):
    SECTION[0] = 'S5 Audit-80 disposition'
    stats = defaultdict(int)
    # (a) explicit padding: n <= r+1 with A-dependent selection, realized in N_r
    for m, r in [(3, 2), (4, 2), (4, 3), (5, 3)]:
        for _ in range(12):
            n = rng.randint(2, r + 1)
            syms = list(range(1, n + 1))
            v = {}
            for a in syms:
                v[a] = rand_dist(rng, range(1, m + 1), 0.3, 8)
                v[a] = {i: v[a].get(i, ZERO) for i in range(1, m + 1)}
            p = rand_dist(rng, syms, 0.0, 9)
            g, fns, heavy = build_padding(v, p, m)
            check(a_side_reach(g) <= r, 'padding root reach <= r')
            assert_no_AB_root(g)
            same_law(law(g, fns), switch_law(m, p, v), 'padding realization')
            stats['padding realized'] += 1
            # probe the lemma's at-most-one-candidate and list-mass steps on this A-dependent switch
            if m <= 4 and n <= 3 and stats['padding probed'] < 6:
                probe_capacity(g, fns, m, syms, p, v, {i: 0 for i in range(1, m + 1)}, [], r=r)
                stats['padding probed'] += 1
    # (b) grouped simulator for r < m-1: m=6, r=4, three groups of two; m=5, r=3, groups (3,2)
    for m, r, groups in [(6, 4, [[1, 2], [3, 4], [5, 6]]), (5, 3, [[1, 2, 3], [4, 5]]), (7, 4, [[1, 2, 3], [4, 5, 6, 7]])]:
        check(len(groups) == m // (m - r) and all(len(gp) >= m - r for gp in groups), 'group sizes')
        for _ in range(3):
            raw = [rng.randint(1, 9) for _ in range(m)]
            pi = {i + 1: Fr(raw[i], sum(raw)) for i in range(m)}
            gprob = sorted(sum((pi[i] for i in gp), ZERO) for gp in groups)
            _, d = radices(gprob)
            check(prod(d) >= factorial(len(groups)), 'grouped capacity >= b!')
            n = prod(d)
            p = rand_dist(rng, range(1, n + 1), 0.0, 9)
            g, fns, _ = build_grouped(pi, groups, p)
            check(a_side_reach(g) <= r, 'group tables reach <= r')
            same_law(law(g, fns), switch_law(m, p, pi), f'grouped simulator m={m}')
            stats['grouped realized'] += 1
    # (c) s=r+1 biases with extra positive branches
    for m in range(3, 10):
        for s_ in range(2, m):
            r = s_ - 1
            eps = Fr(1, 2 * s_ * (s_ * s_ - 1))
            act = [Fr(1, s_) + eps] * (s_ - 1) + [Fr(1, s_) - (s_ - 1) * eps]
            check(act[-1] == Fr(1, s_) - Fr(1, 2 * s_ * (s_ + 1)), 'last active start value')
            cut = Fr(1, 4 * s_ * (s_ + 1))
            act[-1] -= cut
            check(Fr(1, s_ + 1) < act[-1] < Fr(1, s_), 'last active still inside')
            rest = [cut / (m - s_)] * (m - s_)
            pis = act + rest
            check(sum(pis) == 1 and all(x > 0 for x in pis), 'all branches positive')
            cap = prod(floor_fr(1 / x) for x in act)
            check(cap == (r + 1) * r ** r, '(r+1) r^r cap')
            check((cap + 1) ** (s_ - r) > cap, 'violation at n=(r+1)r^r+1')
        for r in range(1, m // 2 + 1):
            s_ = 2 * r
            check((4 * r * r + 1) ** (s_ - r) > s_ ** s_, '4r^2+1 violates uniform-floor bound')
            check((4 * r * r) ** (s_ - r) <= s_ ** s_, '4r^2 is the uniform-floor threshold')
    # (d) codeword bins: binned ternary six-cell switch realized with only AC, AD roots
    Q6 = {}
    for h in (0, 1, 2):
        Q6[(h, 0, (h, 0))] = Fr(1, 3) * Fr(3, 5)
        Q6[(h, 1, (0, h))] = Fr(1, 3) * Fr(2, 5)
    g, fns = build_codeword(2, Q6, [0, 1], [[0, 1, 2], [0, 1, 2]], [0, 1, 2])
    check(a_side_reach(g) == 1 and 'X' not in g.roots, 'only AC, AD roots')
    out = law(g, fns)
    binned = defaultdict(Fr)
    for k, x in out.items():
        binned[(k[0][0], k[1], k[2:])] += x
    same_law(dict(binned), Q6, 'six-cell binned switch realized')
    check(len({k[0] for k in out}) == 6, 'six fine symbols used')
    stats['codeword six-cell'] += 1
    for _ in range(15):
        m = rng.choice([2, 3])
        Halph = [0, 1, 2]
        Balph = [0, 1]
        Talph = [[0, 1]] * m
        Q = rand_dist(rng, [(h, b, t) for h in Halph for b in Balph for t in word_space(Talph, m)], 0.5)
        g, fns = build_codeword(m, Q, Balph, Talph, Halph)
        out = law(g, fns)
        binned = defaultdict(Fr)
        for k, x in out.items():
            binned[(k[0][0], k[1], k[2:])] += x
        same_law(dict(binned), Q, 'codeword bins realize random measured table')
        stats['codeword random'] += 1
    # (e) radices of (1/6,1/3,1/2)
    check(radices([Fr(1, 6), Fr(1, 3), Fr(1, 2)])[1] == [6, 2, 1], 'ascending radices')
    check(radices([Fr(1, 2), Fr(1, 3), Fr(1, 6)])[1] == [2, 1, 1], 'descending radices')
    return dict(stats)


# ------------------------------------------- S6: integration cross-checks ---

def rref_rows(A, b):
    M = [list(r) + [bb] for r, bb in zip(A, b)]
    rows, ncol = len(M), len(A[0])
    piv_r = 0
    for c in range(ncol):
        p = next((r for r in range(piv_r, rows) if M[r][c] != 0), None)
        if p is None:
            continue
        M[piv_r], M[p] = M[p], M[piv_r]
        for r in range(rows):
            if r != piv_r and M[r][c] != 0:
                f = M[r][c] / M[piv_r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[piv_r])]
        piv_r += 1
    for r in range(piv_r, rows):
        check(M[r][-1] == 0, 'inconsistent equality system')
    return [row[:-1] for row in M[:piv_r]], [row[-1] for row in M[:piv_r]]


def lp_max(A, b, c):
    """max c.x s.t. A x = b, x >= 0 (bounded feasible region), exact vertex enumeration."""
    A, b = rref_rows(A, b)
    k, n = len(A), len(c)
    best = None
    for basis in itertools.combinations(range(n), k):
        sol = solve_exact([[A[r][j] for j in basis] for r in range(k)], b)
        if sol is None or any(x < 0 for x in sol):
            continue
        val = sum((c[j] * x for j, x in zip(basis, sol)), ZERO)
        best = val if best is None else max(best, val)
    check(best is not None, 'LP infeasible')
    return best


def lift_lp(rates, Pz, S, colf, marginal=None):
    """variables P(a,z); constraints: per-z mass, per-(h,z) image, optional fine marginal.
    Returns the maximum mismatch mass P(A != S)."""
    syms = list(range(len(rates)))
    zs = sorted(Pz)
    var = [(a, z) for z in zs for a in syms]
    A, b = [], []
    for z in zs:
        target = colf(rates[S[z]])
        for h in range(len(target)):
            A.append([colf(rates[a])[h] if zz == z else ZERO for (a, zz) in var])
            b.append(Pz[z] * target[h])
    if marginal is not None:
        for a0 in syms:
            A.append([ONE if a == a0 else ZERO for (a, zz) in var])
            b.append(marginal[a0])
    cvec = [ONE if a != S[z] else ZERO for (a, z) in var]
    return lp_max(A, b, cvec)


def s6_integration(rng):
    SECTION[0] = 'S6 integration cross-checks'
    stats = {}
    # (a) Section 1 six-cell certificate: exact maximal mismatch over all lifts
    rates = [Fr(1, 4), Fr(1, 2), Fr(3, 4)]
    Pz, S = {}, {}
    for a in range(3):
        Pz[(0, a, 0)] = Fr(1, 5)
        Pz[(1, 0, a)] = Fr(2, 15)
        S[(0, a, 0)] = a
        S[(1, 0, a)] = a
    one = lift_lp(rates, Pz, S, column1)
    two = lift_lp(rates, Pz, S, column)
    known = lift_lp(rates, Pz, S, column1, marginal={a: Fr(1, 3) for a in range(3)})
    check(one > 0, 'one read leaves the six-cell lift ambiguous')
    check(two == 0, 'two-read count pins the six-cell lift')
    check(known == 0, 'one read plus known marginal pins the six-cell lift')
    stats['six-cell max mismatch: one read / two reads / one read+marginal'] = (str(one), str(two), str(known))
    # an explicit one-read lift that is binary (so lies in N_1 by the binary lemma) is the endpoint lift
    Q1 = image({(S[z], z): Pz[z] for z in Pz}, {a: column1(rates[a]) for a in range(3)})
    lift = endpoint_lift(Q1, {a: rates[a] for a in range(3)}, sorted(Pz))
    check(len({a for a, _ in lift}) == 2, 'endpoint lift of six-cell law is binary')
    # (b) Theorem 8 (m=2) consistency: simulator capacity == list cap == floor(1/min(r,1-r)) for r != 1/2
    for den in range(3, 40):
        for num in range(1, den):
            rr = Fr(num, den)
            if rr == Fr(1, 2):
                continue
            lo = min(rr, 1 - rr)
            sim = prod(radices(sorted([rr, 1 - rr]))[1])
            cap = floor_fr(1 / rr) * floor_fr(1 / (1 - rr))
            check(sim == cap == floor_fr(1 / lo), 'm=2 simulator, list cap and Theorem 8 agree')
    check(prod(radices([Fr(1, 2), Fr(1, 2)])[1]) == 2 and 2 * 2 == 4, 'fair m=2: simulator 2, list cap 4')
    stats['m=2, r != 1/2'] = 'simulator capacity = list cap = floor(1/min(r,1-r)) (Theorem 8 exact)'
    # (c) list-lemma optimal upper bound vs Theorem 17 display
    rows = []
    for m in range(2, 8):
        best, ks = best_list_upper(m, m * (m - 1) ** (m - 1))
        rows.append((m, factorial(m) + 1, best + 1, m * (m - 1) ** (m - 1) + 1))
        if m >= 4:
            check(best < m * (m - 1) ** (m - 1), 'display is not the optimum of the lemma for m >= 4')
    stats['(m, lower m!+1, lemma-optimal upper, displayed upper)'] = rows
    return stats


# ------------------------------------------------------------------ main ----

def main():
    rl = resource.getrlimit(resource.RLIMIT_AS)
    print(f'Python {sys.version.split()[0]}; optimize={sys.flags.optimize}; '
          f'CUDA_VISIBLE_DEVICES={os.environ.get("CUDA_VISIBLE_DEVICES")!r}; RLIMIT_AS={rl[0]}')
    check(sys.flags.optimize >= 1, 'run with python -O')
    rng = random.Random(9696)
    for fn in (s1_binary, s2_capacity, s3_theorem16, s4_theorem17, s5_disposition, s6_integration):
        res = fn(rng)
        print(f'PASS {SECTION[0]}: {COUNTS[SECTION[0]]} checks')
        for k, v in res.items():
            print(f'   {k}: {v}')
    print(f'DONE: {NCHK} exact checks passed.  Finite instances only; not a proof for arbitrary measurable roots.')


if __name__ == '__main__':
    main()
