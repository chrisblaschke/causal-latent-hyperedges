"""Independent finite checks for the proposed Manuscript 1 section. Standard library only.
All masses, including intermediate kernel and table probabilities, are integers or Fractions.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, prod
import os
import resource
import sys

N = 0
ONE = F(1)
ZERO = F(0)


def check(ok, why):
    global N
    N += 1
    if not ok:
        raise ArithmeticError(why)


def norm(d):
    total = sum(d.values(), ZERO)
    check(total > 0 and all(v >= 0 for v in d.values()), 'invalid weights')
    return {k: F(v) / total for k, v in d.items() if v}


def tv(p, q):
    return sum((abs(p.get(k, 0) - q.get(k, 0)) for k in p.keys() | q.keys()), ZERO) / 2


def same(d, p, msg):
    check(tv(d, p) == 0 and sum(d.values()) == 1, msg)


def discrete_table(rows):
    # One finite quantile root for a whole response table. Keys are prefixes.
    # Entries may be dependent within the table; different levels are independent.
    cuts = {ZERO, ONE}
    cdfs = {}
    for pref, dist in rows.items():
        acc = ZERO
        cdfs[pref] = []
        for symbol, mass in sorted(dist.items()):
            acc += mass
            cuts.add(acc)
            cdfs[pref].append((acc, symbol))
        check(acc == 1, 'row normalization')
    axis = sorted(cuts)
    return [(v - u, {k: next(j for end, j in row if end > u) for k, row in cdfs.items()})
            for u, v in zip(axis, axis[1:])]


def chain(law, context=()):
    # law on words of one length, context optionally prepended to the table keys.
    m = len(next(iter(law)))
    accum = [defaultdict(Counter) for _ in range(m)]
    for w, mass in law.items():
        if mass:
            for i in range(m):
                accum[i][context + w[:i]][w[i]] += mass
    return [{p: norm(row) for p, row in level.items()} for level in accum]


def path(tables, context=()):
    pref = context
    for table in tables:
        pref += (table[pref],)
    return pref[len(context):]


def draws(levels):
    for atoms in product(*levels):
        yield prod(atom[0] for atom in atoms), [atom[1] for atom in atoms]


def couple(mu, nu):
    # Exact capacitated augmenting paths on the graph with the diagonal removed.
    src, sink = 'src', 'sink'
    res = defaultdict(Counter)
    for b, v in mu.items():
        res[src][(0, b)] = v
    for c, v in nu.items():
        res[(1, c)][sink] = v
    for b, c in product(mu, nu):
        if b != c:
            res[(0, b)][(1, c)] = ONE
    while True:
        queue = [src]
        parents = {src: None}
        for v in queue:
            for w, mass in res[v].items():
                if mass > 0 and w not in parents:
                    parents[w] = v
                    queue.append(w)
            if sink in parents:
                break
        if sink not in parents:
            break
        arcs = []
        v = sink
        while v != src:
            arcs.append((parents[v], v))
            v = parents[v]
        delta = min(res[v][w] for v, w in arcs)
        for v, w in arcs:
            res[v][w] -= delta
            res[w][v] += delta
    plan = {(b, c): res[(1, c)][(0, b)] for b, c in product(mu, nu) if b != c and res[(1, c)][(0, b)]}
    check(all(sum(v for (i, j), v in plan.items() if i == b) == mu[b] for b in mu), 'Hall row')
    check(all(sum(v for (i, j), v in plan.items() if j == c) == nu[c] for c in nu), 'Hall column')
    return plan


def chain_entries(rows, pref=(), weight=ONE):
    if len(pref) == len(rows):
        yield pref, weight
    else:
        for symbol, mass in rows[len(pref)][pref].items():
            yield from chain_entries(rows, pref + (symbol,), weight * mass)


def binary(rows, p, m, requested=None):
    # rows[a] is P(b,t | a); simulate using only the stated information at each node.
    target = {(a, b, t): pa * v for a, pa in p.items() for (b, t), v in rows[a].items() if v}
    br = {a: Counter() for a in p}
    for a in p:
        for (b, _), v in rows[a].items():
            br[a][b] += v
    branches = sorted({b for row in br.values() for b in row})
    hs = [b for b in branches if sum(row[b] for row in br.values()) >= 1]
    out = Counter()
    if len(p) == 1:
        a = next(iter(p))
        for w, v in chain_entries(chain({(b,) + t: q for (b, t), q in rows[a].items()})):
            out[a, w[0], w[1:]] += v
    elif hs:
        h = hs[0] if requested is None else requested
        check(h in hs, 'wrong heavy branch')
        cells = {c for row in rows.values() for c in row if c[0] != h}
        env = {c: max(row.get(c, 0) for row in rows.values()) for c in cells}
        check(sum(env.values()) <= 2 - sum(v[h] for v in br.values()) <= 1, 'heavy envelope')
        proposal = dict(env)
        proposal[None] = ONE - sum(env.values())
        baseline = {}
        Q = Counter()
        for a in p:
            slice_a = {t: v for (b, t), v in rows[a].items() if b == h and v}
            baseline[a] = norm(slice_a) if slice_a else {(1,) * m: ONE}
            for t, mass in baseline[a].items():
                Q[t] += p[a] * mass
        block = [discrete_table(level) for level in chain(Q)]
        for vl, tables in draws(block):
            predicted = path(tables)
            # A queries all tables then uses its private posterior coin.
            for a, pa in p.items():
                qa = pa * baseline[a].get(predicted, 0) / Q[predicted]
                for c, vc in proposal.items():
                    if not vc:
                        continue
                    accept = rows[a].get(c, 0) / vc if c is not None else ZERO
                    check(0 <= accept <= 1, 'acceptance')
                    weight = vl * qa * vc
                    if accept:
                        b, word = c
                        out[a, b, word] += weight * accept
                    # Receivers on h have no proposal input; only their own table and prefix.
                    observed = path(tables)
                    out[a, h, observed] += weight * (1 - accept)
    else:
        keys = list(p)
        plan = couple(br[keys[0]], br[keys[1]])
        for pair, vf in plan.items():
            for j, a in enumerate(keys):
                b = pair[j]
                dec = keys[pair.index(b)]
                conditional = norm({t: v for (k, t), v in rows[dec].items() if k == b and v})
                for t, v in chain_entries(chain(conditional)):
                    out[a, b, t] += vf * p[a] * v
    same(out, target, 'reconstructed binary table')


def binary_cases():
    # 2-, 3- and 4-receiver structural-zero cases, including 1+0, equality,
    # overlapping proposal cells, strictly heavy, no off-h cell, all light.
    specs = [([1], [1]), ([1, 0], [0, 1]), ([1, 1], [1, 1]),
             ([3, 1, 0], [1, 2, 1]), ([5, 2, 1], [4, 3, 1]),
             ([1, 1, 1], [1, 1, 1]), ([2, 3, 3], [3, 2, 3])]
    for m in (2, 3, 4):
        binary({7: {(2, (1,) * m): ONE}}, {7: ONE}, m)
        for weights in specs:
            rows = {}
            for a in range(2):
                row = Counter()
                for b, pb in norm(dict(enumerate(weights[a]))).items():
                    words = norm({w: (1 + (a + b + sum(w)) % 3) * int((sum(w) + a + b) % 4 != 3)
                                  for w in product(range(2), repeat=m)})
                    for t, v in words.items():
                        row[b, t] = pb * v
                rows[a] = row
            binary(rows, {0: F(2, 5), 1: F(3, 5)}, m)
        # Choose the equality branch with null baseline for row 0 (not row 1).
        binary({0: {(0, (0,) * m): ONE}, 1: {(1, (1,) * m): ONE}}, {0: F(1, 2), 1: F(1, 2)}, m, 1)


def column(t):
    return ((1 - t) ** 2, 2 * t * (1 - t), t ** 2)


def score(t, h):
    return (h == 2) - h * t + t ** 2


def observed(raw, rates, count):
    out = Counter()
    for (a, z), v in raw.items():
        col = column(rates[a]) if count else (1 - rates[a], rates[a])
        for h, c in enumerate(col):
            out[h, z] += v * c
    return out


def channel_cases():
    grid = [F(i, 12) for i in range(13)]
    for s, t in product(grid, repeat=2):
        c = column(t)
        check(sum(c) == 1 and all(v >= 0 for v in c), 'stochastic column')
        check(c[1] / 2 + c[2] == t and c[2] == t*t, 'moments')
        ws = [score(s, h) for h in range(3)]
        check(min(ws) >= F(-1, 4) and max(ws) <= 1, 'score range')
        e = sum(x*y for x, y in zip(ws, c))
        check(e == (t-s)**2 and (e == 0) == (s == t), 'exposed point, including endpoints')
    rates = [F(1, 6), F(1, 3), F(1, 2)]
    g = F(1, 6)
    # Arbitrary downstream cells encode S=z[1][z[0]], not a second instrument.
    zset = [(b, t) for b in range(2) for t in product(range(3), repeat=2)]
    S = lambda z: z[1][z[0]]
    ideal = {(a, (b, (a, 0) if b == 0 else (0, a))): v for a in range(3)
             for b, v in enumerate((F(1, 5), F(2, 15)))}
    qstar = observed(ideal, rates, True)
    for seed in range(10):
        raw = norm({(a, z): (1 + (a+2)*(sum(z[1])+3*z[0]+seed)) % 9 for a, z in product(range(3), zset)})
        q = observed(raw, rates, True)
        e = sum(v*score(rates[S(z)], h) for (h, z), v in q.items())
        err = sum(v for (a, z), v in raw.items() if a != S(z))
        v = tv(q, qstar)
        check(err*g*g <= e <= 5*v/4 and tv(raw, ideal) <= v*(1+F(5, 4)/g**2), 'TV transfer')
        for cand_rates in [rates, [F(2, 5)]*3, [ONE, ZERO, ONE]]:
            qbit = observed(raw, cand_rates, False)
            lo, hi = min(cand_rates), max(cand_rates)
            lift = Counter()
            for z in zset:
                vz = qbit[1, z]+qbit[0, z]
                w = (qbit[1, z]-lo*vz)/(hi-lo) if hi > lo else ZERO
                lift[cand_rates.index(hi), z] += w
                lift[cand_rates.index(lo), z] += vz-w
            same(observed(lift, cand_rates, False), qbit, 'binary lift')
            p = Counter()
            for (a,z), v0 in lift.items():
                p[a] += v0
            rows = {a: norm({z: v0 for (i,z), v0 in lift.items() if i==a}) for a in p if p[a]}
            binary(rows, {a: p[a] for a in rows}, 2)
    # Equal prior by mixing permutations of an ideal label; first-moment deficits
    # give precisely the mean square discrepancy even for nontrivial couplings.
    for perm in permutations(range(3)):
        k = sum((rates[perm[s]]-rates[s])**2 for s in range(3))/3
        check(k == 2*sum(rates[s]*(rates[s]-rates[perm[s]]) for s in range(3))/3, 'fixed prior identity')
    for w in grid:
        e = sum(score(rates[0], h)*((1-w)*column(rates[0])[h]+w*column(rates[1])[h]) for h in range(3))
        check(e == w*g*g, 'sharp coefficient')
    for t in grid[2:-2]:
        delta = [(x+y)/2-z for x,y,z in zip(column(t-g), column(t+g), column(t))]
        check(delta == [g*g, -2*g*g, g*g] and sum(map(abs, delta))/2 == 2*g*g, 'quadratic loss')
    for eta in grid:
        flipped = [eta+(1-2*eta)*t for t in rates]
        check(min((x-y)**2 for x,y in combinations(flipped, 2)) == (1-2*eta)**2*g*g, 'flip gap')
        for t, u in zip(rates, flipped):
            law = Counter()
            for x,y,f,k in product(range(2), repeat=4):
                law[(x^f)+(y^k)] += prod([t if x else 1-t, t if y else 1-t,
                                          eta if f else 1-eta, eta if k else 1-eta])
            same(law, dict(enumerate(column(u))), 'independently flipped bits')
    # More than two bins: the measured six-cell switch has a compatible six-code lift.
    pb = Counter()
    bt = defaultdict(Counter)
    post = defaultdict(Counter)
    for (h, (b, t)), v in ideal.items():
        pb[b] += v
        bt[b][t] += v
        post[b, t][h] += v
    rows = [dict(), dict()]
    for b in pb:
        for i, level in enumerate(chain(norm(bt[b]), (b,))):
            rows[i].update(level)
    recovered = Counter()
    for vl, tables in draws([discrete_table(level) for level in rows]):
        for b, vb in pb.items():
            t = path(tables, (b,))
            for h, vh in norm(post[b,t]).items():
                code = 2*h+b
                b_real = code % 2
                t_real = path(tables, (b_real,))
                recovered[code//2, (b_real, t_real)] += vl*vb*vh
    same(recovered, ideal, 'ternary refit counterexample')
    check(3*F(2,5)>1 and 3 > (1//F(3,5))*(1//F(2,5)), 'six-cell exclusion')


def bound(p, lists, caps, r):
    # lists[i][a] is the measure of local views whose conditional support contains a.
    # Verify the fractional-power result without evaluating any irrational power:
    # normalized geometric mean <= arithmetic mean (both raised to the s-th power).
    for s in range(r+1, len(lists)+1):
        for I in combinations(range(len(lists)), s):
            budget = ZERO
            for a, pa in p.items():
                u = [lists[i][a] for i in I]
                C = prod(caps[i] for i in I)
                check(pa**r <= prod(u), 'Finner/list product')
                av = sum((v/F(caps[i]) for v, i in zip(u,I)), ZERO)/s
                check(pa**r/C <= prod(u)/F(C) <= av**s, 'general p Holder certificate')
                budget += av
            check(budget <= 1, 'normalized list budgets')
            if len(set(p.values())) == 1:
                check(len(p)**(s-r) <= C, 'uniform list bound')


def radices(pi):
    return tuple(sum(pi[i:], ZERO)//v for i,v in enumerate(pi))


def simulate(pi, n, correlated, members=None):
    m = len(pi)
    ds = radices(pi)
    words = list(product(*(range(d) for d in ds)))
    # Omit some scattered words, not just a terminal block.
    labels = (words[::2]+words[1::2])[:n]
    p = norm({w: (1+sum(w)%2 if correlated else 1) for w in labels})
    levels = [discrete_table(row) for row in chain(p)]
    totals = Counter()
    physical = Counter()
    if members is not None:
        m_phys = sum(len(row) for row in members)
        check(m_phys==6 and all(m_phys-len(row)<=4 and sum(row.values())==1 for row in members), 'group reach/within-group probabilities')
    views = [defaultdict(Counter) for _ in pi]
    arrival = defaultdict(Counter)
    sel = defaultdict(Counter)
    alpha = [d*v/sum(pi[i:]) for i,(d,v) in enumerate(zip(ds,pi))]
    check(all(0<x<=1 for x in alpha) and ds[-1] == 1 and alpha[-1] == 1, 'hazards')
    def decode(i, seen, own_proposal):
        w = ()
        for j in range(m):
            w += (own_proposal if j == i else seen[j][w],)
        return w
    for idx in product(*(range(len(level)) for level in levels)):
        tables = [levels[i][k][1] for i,k in enumerate(idx)]
        vl = prod(levels[i][k][0] for i,k in enumerate(idx))
        a = path(tables)
        for i in range(m):
            views[i][idx[:i]+idx[i+1:]][a] += vl
        for prop in words:
            left = ONE
            for i in range(m):
                arrival[a][i] += vl*left/len(words)
                selected = left*alpha[i] if prop[i]==a[i] else ZERO
                left -= selected
                if not selected:
                    continue
                sel[a][i] += vl*selected/len(words)
                seen = {j: tbl for j,tbl in enumerate(tables) if j != i}
                decoded = decode(i, seen, prop[i])
                ts = tuple(decoded if j==i else None for j in range(m))
                mass = vl*selected/len(words)
                totals[a,i,ts] += mass
                if members is not None:
                    for receiver, v in members[i].items():
                        # Each group member has the same allowed tables; it decodes only if selected.
                        t_phys = tuple(decode(i, seen, prop[i]) if j==receiver else None for j in range(m_phys))
                        physical[a,receiver,t_phys] += mass*v
            check(not left, 'last branch accepts')
    target = {(a,i,tuple(a if j==i else None for j in range(m))): pa*pi[i] for a,pa in p.items() for i in range(m)}
    same(totals, target, 'full mixed-radix law')
    if members is not None:
        phys_target = {(a,k,tuple(a if j==k else None for j in range(m_phys))): pa*pi[i]*w
                       for a,pa in p.items() for i,row in enumerate(members) for k,w in row.items()}
        same(physical, phys_target, 'exact six-receiver grouped law')
    u = [Counter() for _ in pi]
    caps = [1//v for v in pi]
    for i in range(m):
        for a in p:
            check(sel[a][i] == p[a]*pi[i] and arrival[a][i] == p[a]*sum(pi[i:]), 'per-word induction')
        for row in views[i].values():
            weight = sum(row.values())
            for a in row:
                u[i][a] += weight
            check(len(row) <= caps[i], 'integer list size')
            integral = ZERO
            for prop in words:
                q = [prod(1-alpha[j] if a[j]==prop[j] else 1 for j in range(i)) *
                     (alpha[i] if a[i]==prop[i] else 0) for a in row]
                check(sum(x>0 for x in q)<=1 and sum(q)<=1, 'pointwise disjointness')
                integral += sum(q, ZERO)/len(words)
            check(integral==len(row)*pi[i] <= 1, 'integrated capacity')
    bound(p,u,caps,m-1)


def comp(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(1,n-k+2):
            for rest in comp(n-i,k-1):
                yield (i,)+rest


def fair_endpoint(m, r):
    # Check the regular-list equality case with one common B-side coin, independent
    # uniform missing-block digits; run the actual modular decoder on every tuple.
    block = m-r
    k = m//block
    u = [Counter() for _ in range(m)]
    p = {}
    for w in product(range(m), repeat=k):
        p[w] = F(1,m**k)
        for x in range(m):
            i = (x+sum(w))%m
            j = i//block
            seen = w[:j]+w[j+1:]
            dec = seen[:j]+((i-x-sum(seen))%m,)+seen[j:]
            check(dec==w, 'fair modular decoder')
        for i in range(m):
            u[i][w] = F(1,m**(k-1))
    bound(p,u,[m]*m,r)
    check((m**k)**(m-r) == m**m, 'fair endpoint equality')


def list_fubini_case():
    # Freeze a predecessor at its prescribed constant. Its kernel may differ from one
    # off the branch-weighted support, as may a private receiver kernel at unreachable inputs.
    # x=L_i, y=complement; K_A can be stochastic even after conditioning on both.
    for x in range(2):
        k = Counter()
        integral = Counter()
        reduced = Counter()
        mutation = ZERO
        for y,u,a in product(range(2),range(5),range(4)):
            ka = (int(a==2*x) if y==0 else {2*x:F(2,3),2*x+1:F(1,3)}.get(a,0))
            q = (F(1,2) if u<2 else ONE) if u<4 and a%2==u%2 else ZERO
            if u==0:
                k[a] += F(ka,2)
            # If no A supported at (x,y) can take this branch, F need not be one.
            pre = F(1,3) if u==4 or (y==0 and u%2) else ONE
            D = (F(1,4) if u==4 else int(a==2*x+u%2))
            M = F(ka)*q/10
            integral['wrong prefix'] += M*(1-pre)
            integral['wrong after prefix'] += M*pre*(1-D)
            integral['without prefix'] += M*(1-D)
            integral['branch mass'] += M
            mutation += M*pre*(1-F(D)/2)
        check(k[2*x]==F(5,6) and k[2*x+1]==F(1,6), 'integrate complement for conditional law')
        L = {a for a in k if k[a]}
        for u in range(5):
            positive = []
            for a in range(4):
                q = (F(1,2) if u<2 else ONE) if u<4 and a%2==u%2 else ZERO
                D = (F(1,4) if u==4 else int(a==2*x+u%2))
                reduced['without prefix'] += k[a]*q*(1-D)/5
                reduced['branch mass'] += k[a]*q/5
                if a in L and q>0:
                    positive.append(a)
            check(len(positive)<=1,'after conditionalization, common good section')
        check(all(integral[key]==0 for key in ('wrong prefix','wrong after prefix','without prefix')), 'all branch-weighted errors vanish')
        check(integral['branch mass']==reduced['branch mass']==F(3,10) and reduced['without prefix']==0, 'exact finite Tonelli')
        check(len(L)*F(3,10)<=1 and mutation>0,'capacity; mutated decoder creates positive error')


def capacity_cases():
    list_fubini_case()
    grouped=(F(1,6),F(1,4),F(7,12))
    check(radices(grouped)==(6,3,1), 'nonuniform group radices')
    simulate(grouped, 18, True, [norm({0:1,1:3}),norm({2:2,3:3}),norm({4:4,5:3})])
    for pi,n in [([1,1],2), ([2,3],2), ([3,2],1), ([1,1,1],6), ([2,2,2],5), ([6,7,7],6),
                 ([1,2,3],12), ([3,2,1],2), ([11,12,13,14],24), ([1,1,1,1],24), ([1,1,1,1],17)]:
        pi = tuple(F(v,sum(pi)) for v in pi)
        check(n<=prod(radices(pi)), 'requested simulator capacity')
        for cor in (True, False):
            simulate(pi,n,cor)
    check(prod(radices((F(1,6), F(1,3), F(1,2))))==12 and
          prod(radices((F(1,2), F(1,3), F(1,6))))==2,'ordering matters')
    for m in range(2,7):
        for parts in comp(13,m):
            pi = sorted(F(v,13) for v in parts)
            d = radices(pi)
            check(all(di >= m-i for i,di in enumerate(d)), 'ascending radices')
            check(factorial(m)<=prod(d)<=prod(1//v for v in pi), 'simulator vs capacity')
    for m,lo,hi in [(2,3,3),(3,7,13),(4,25,109),(5,121,1281),(6,721,18751),
                    (7,5041,326593),(8,40321,6588345)]:
        for s in range(2,m+1):
            eps=F(1,2*s*(s*s-1))
            leak=F(1,4*s*(s+1)) if m>s else ZERO
            pi = [F(1,s)+eps]*(s-1) + [F(1,s)-(s-1)*eps-leak]
            if m>s:
                pi += [leak/(m-s)]*(m-s)
            check(sum(pi)==1 and min(pi)>0 and [1//v for v in pi[:s]]==[s-1]*(s-1)+[s], 'bias floor threshold')
        check(lo==factorial(m)+1 and hi==m*(m-1)**(m-1)+1,'factorial bracket')
        for r in range(1,m):
            check((m**m+1)**(m-r)>m**m,'calibrated raw obstruction')
            if m>=2*r:
                check((4*r*r+1)**r > (2*r)**(2*r), '2r-branch upper bound')
    for m,r in [(2,1),(3,2),(4,2),(4,3)]:
        fair_endpoint(m,r)
    # At pi=1/k a length-k list is possible; just above it, even with receiver
    # private randomization, overlapping positive branch kernels cannot give zero error.
    for k in range(2,8):
        for d in (F(-1,10*k*k), ZERO, F(1,10*k*k)):
            pi=F(1,k)+d
            check((1//pi) == k-(d>0), 'integer jump')
        for prob in (ZERO,F(1,3),ONE):
            err=F(1,2)*(1-prob)+F(1,3)*prob
            check(err>=F(1,3),'two candidates cannot share even a randomized decoder')


def padding(v):
    # Uniformly split a heavy column into ceil(column sum) copies. Keep all light columns.
    n,m = len(v),len(v[0])
    count = [max(1,-(-sum(row[j] for row in v)//1)) for j in range(m)]
    col = [j for j,w in enumerate(count) for _ in range(w)]
    matrix = [[row[j]/count[j] for j in col] for row in v]
    D = len(col)
    deficit = [1-sum(row[j] for row in matrix) for j in range(D)]
    check(D>=n and min(deficit)>=0 and sum(deficit)==D-n,'padding deficit')
    if D>n:
        matrix += [[v0/(D-n) for v0 in deficit] for _ in range(D-n)]
    check(all(sum(row)==1 for row in matrix) and all(sum(c)==1 for c in zip(*matrix)), 'padded square')
    recovered = [Counter() for _ in range(n)]
    realized = Counter()
    p = norm({a:1+a for a in range(n)})
    total = ZERO
    while total<1:
        perm = next((z for z in permutations(range(D)) if all(matrix[i][j]>0 for i,j in enumerate(z))),None)
        check(perm is not None, 'Hall matching')
        mass = min(matrix[i][j] for i,j in enumerate(perm))
        for i,j in enumerate(perm):
            matrix[i][j] -= mass
            if i<n:
                recovered[i][col[j]] += mass
        heavy = {j for j,q in enumerate(count) if q>1}
        image=[col[j] for j in perm[:n]]
        check(len(heavy)<n and all(image.count(j)<=1 for j in set(image)-heavy), 'light branch injection')
        for a,j in enumerate(image):
            decoded = a if j in heavy else image.index(j)
            ts = tuple(decoded if k==j else None for k in range(m))
            realized[a,j,ts] += mass*p[a]
        total+=mass
    for i,row in enumerate(recovered):
        same(row, dict(enumerate(v[i])), 'recombined plan row')
    target = {(a,j,tuple(a if k==j else None for k in range(m))): pa*v[a][j]
              for a,pa in p.items() for j in range(m)}
    same(realized,target,'treatment-dependent switch through decoded plans')


def other_cases():
    for v in [[[1]], [[3,1],[2,2]], [[4,1,0],[4,1,0],[1,3,1]], [[0,1,0],[1,0,0],[0,0,1]],
              [[9,7,0,0],[9,7,0,0],[7,9,0,0]], [[1,2,1,1],[2,1,1,1]]]:
        padding([[F(x,sum(row)) for x in row] for row in v])
    # Optional report-only attribution examples (distinct failure modes at a cut).
    for n in range(2,9):
        risk = [F(sum(((u+x)%n != u) for u in range(n)), n) for x in range(n)]
        arm = [F(sum(j!=u for u in range(n)),n) for j in range(n)]
        check(risk[:2]==[0,1] and set(arm)=={1-F(1,n)},'surrogate plug-in error')
    check([F(sum(x^(x^z) for x in range(2)),2) for z in range(2)]==[0,1], 'XOR')
    check([F(sum(x&(x^z) for x in range(2)),2) for z in range(2)]==[F(1,2),0], 'AND')


def main():
    check(sys.flags.optimize>0 and os.environ.get('CUDA_VISIBLE_DEVICES')=='', 'require -O and CPU only')
    soft,_=resource.getrlimit(resource.RLIMIT_AS)
    check(0<soft<=8000000*1024, 'address-space limit missing')
    print(f'Python {sys.version.split()[0]}; optimize={sys.flags.optimize}; CUDA_VISIBLE_DEVICES is empty; RLIMIT_AS={soft} bytes',flush=True)
    for test in (binary_cases,channel_cases,capacity_cases,other_cases):
        before=N
        test()
        print(f'PASS {test.__name__}: {N-before:,} checks',flush=True)
    print(f'DONE: {N:,} exact guards passed. Finite checks, not proofs for arbitrary root spaces.')


if __name__ == '__main__':
    main()
