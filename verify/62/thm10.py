"""Audit 62: independent verifier for Theorem 10's raw data file (scratch/60/binary-bc-witnesses.json.gz).
Reads ONLY the JSON data. Interpretation (inferred from the report text, confirmed by the checks passing):
  key  = '-'-joined sorted type masks; a type is a 4-bit mask over cells (b,c) with bit index 2b+c
  val  = [Atab[y][z] -> index into key's type list, Btab[x][t] -> b, Ctab[x][y][b] -> c]
Model in G_g: X,Y,Z uniform full support; A=Atab(Y,Z), B=Btab(X,A), C=Ctab(X,Y,B), D must equal A
and be a function of (X,Z,B,C). Required support: {(t,b,c,t): (b,c) in t}.
Part 2 lifts certificates to random original supports (|B|,|C|<=2, larger A, D) through the group
action and the lifting argument, and checks the support in G_g with engine.support.
"""
import gzip, json, random, hashlib
from itertools import product
from engine import check, support

from pathlib import Path

PATH = Path(__file__).with_name("binary-bc-witnesses.json.gz")
SHA = "11b7fff04fa9868f6fc6c2bcb6b6a892d1af7b3318ffe0410255812695b5b647"

CELLS = [(b, c) for b in range(2) for c in range(2)]  # bit 2b+c


def cells_of(m):
    return {(b, c) for (b, c) in CELLS if m >> (2 * b + c) & 1}


def mask_of(cs):
    return sum(1 << (2 * b + c) for (b, c) in cs)


SINGLES = [mask_of({x}) for x in CELLS]
BOTH = [m for m in range(1, 16) if {b for b, _ in cells_of(m)} == {0, 1}]
TYPES = sorted(SINGLES + BOTH)
check(len(TYPES) == 13, "13 types")

# group: flip B (fb), permute C in branch 0 (p0), in branch 1 (p1)
GROUP = list(product((0, 1), repeat=3))


def act_cell(g, cell):
    fb, p0, p1 = g
    b, c = cell
    c2 = c ^ (p0 if b == 0 else p1)
    return (b ^ fb, c2)


def act_mask(g, m):
    return mask_of({act_cell(g, x) for x in cells_of(m)})


def act_set(g, T):
    return frozenset(act_mask(g, m) for m in T)


def has_common_b(T):
    return any(all(b in {bb for bb, _ in cells_of(m)} for m in T) for b in (0, 1))


def orbits():
    allsets = [frozenset(TYPES[i] for i in range(13) if s >> i & 1) for s in range(1, 1 << 13)]
    common = [T for T in allsets if has_common_b(T)]
    other = [T for T in allsets if not has_common_b(T)]
    seen, reps = set(), []
    for T in other:
        if T in seen:
            continue
        orb = {act_set(g, T) for g in GROUP}
        seen |= orb
        reps.append(orb)
    return len(allsets), len(common), len(other), reps


def check_cert(types, A, B, C):
    nY, nZ, nX = len(A), len(A[0]), len(B)
    check(all(len(r) == nZ for r in A), "A ragged")
    check(len(C) == nX and all(len(C[x]) == nY for x in range(nX)), "C shape")
    check(all(len(B[x]) == len(types) for x in range(nX)), "B shape")
    Dtab = {}
    got = set()
    for x, y, z in product(range(nX), range(nY), range(nZ)):
        t = A[y][z]
        check(0 <= t < len(types), "A range")
        b = B[x][t]
        check(b in (0, 1), "B range")
        c = C[x][y][b]
        check(c in (0, 1), "C range")
        key = (x, z, b, c)
        if Dtab.setdefault(key, t) != t:
            return None
        got.add((t, b, c))
    want = {(i, b, c) for i, m in enumerate(types) for (b, c) in cells_of(m)}
    if got != want:
        return None
    return nX * nY * nZ, Dtab


def lift_test(data, keysets, rng, ntests):
    """End-to-end: random original supports S with |B|,|C|<=2, prototype from certificate via group."""
    rep_of = {}
    for k, T in keysets.items():
        for g in GROUP:
            rep_of[act_set(g, T)] = (k, g)
    done = 0
    while done < ntests:
        nA, nD = rng.randint(2, 6), rng.randint(1, 3)
        S = set()
        for a in range(nA):
            if rng.random() < 0.5:  # anchor: one b
                b = rng.randrange(2)
                cs = [c for c in range(2) if rng.random() < 0.6] or [rng.randrange(2)]
                cells = {(b, c) for c in cs}
            else:
                cells = {(b, c) for (b, c) in CELLS if rng.random() < 0.5}
                if {b for b, _ in cells} != {0, 1}:
                    continue
            for (b, c) in cells:
                ds = [d for d in range(nD) if rng.random() < 0.5] or [rng.randrange(nD)]
                S |= {(a, b, c, d) for d in ds}
        As = sorted({e[0] for e in S})
        cellsA = {a: {(b, c) for (aa, b, c, _) in S if aa == a} for a in As}
        typ = {}  # a -> list of types
        for a in As:
            if len({b for b, _ in cellsA[a]}) == 1:
                typ[a] = [mask_of({x}) for x in cellsA[a]]
            else:
                typ[a] = [mask_of(cellsA[a])]
        T = frozenset(t for a in As for t in typ[a])
        if has_common_b(T):
            continue
        k, g = rep_of[T]
        types = [int(s) for s in k.split("-")]
        At, Bt, Ct = data[k]
        res = check_cert(types, At, Bt, Ct)
        Dtab = res[1]
        # T = g(K): key cell x corresponds to original cell g(x); the group has order-4 elements, so invert properly
        ginv = [h for h in GROUP if all(act_cell(h, act_cell(g, x)) == x for x in CELLS)][0]
        orig_mask = [act_mask(g, m) for m in types]
        members = {i: [a for a in As if orig_mask[i] in typ[a]] for i in range(len(types))}
        check(all(members[i] for i in range(len(types))), "every type represented")
        fvecs = list(product(*[members[i] for i in range(len(types))]))
        nX, nY, nZ = len(Bt), len(At), len(At[0])
        roots = {"X": list(range(nX)), "Y": list(range(nY)), "Z": [(z, f) for z in range(nZ) for f in fvecs]}
        fb = g[0]

        def KA(y, zf):
            z, f = zf
            return {f[At[y][z]]}

        check(all(act_cell(g, (b, 0))[0] == b ^ fb for b in range(2)), "fb")

        def KB(a, x):
            if len({b for b, _ in cellsA[a]}) == 1:
                return {next(iter(cellsA[a]))[0]}
            i = [j for j in range(len(types)) if orig_mask[j] == typ[a][0]][0]
            return {Bt[x][i] ^ fb}

        def KC(b, x, y):
            bk = b ^ fb
            ck = Ct[x][y][bk]
            # inverse cell map: key cell (bk,ck) -> original act_cell(g,(bk,ck))
            ob, oc = act_cell(g, (bk, ck))
            check(ob == b, "branch map")
            return {oc}

        def KD(b, c, x, zf):
            z, f = zf
            bk, ck = act_cell(ginv, (b, c))
            i = Dtab.get((x, z, bk, ck))
            if i is None:
                return {0}  # unreachable input
            a = f[i]
            return {d for (aa, bb, cc, d) in S if (aa, bb, cc) == (a, b, c)}

        got = support("G_g", roots, KA, KB, KC, KD)
        check(got == S, f"lift mismatch for key {k} g={g}")
        done += 1
    return done


def main():
    raw = open(PATH, "rb").read()
    check(hashlib.sha256(raw).hexdigest() == SHA, "sha mismatch")
    data = json.loads(gzip.decompress(raw))
    n_all, n_common, n_other, reps = orbits()
    print(f"type sets: {n_all} nonempty; {n_common} with common B value; {n_other} others in {len(reps)} orbits")
    keysets = {k: frozenset(int(s) for s in k.split("-")) for k in data}
    check(all(sorted(T) == [int(s) for s in k.split("-")] for k, T in keysets.items()), "keys sorted")
    hit = [sum(1 for T in keysets.values() if T in orb) for orb in reps]
    check(all(h == 1 for h in hit), "each orbit exactly one key")
    check(len(keysets) == len(reps), "no extra keys")
    total = 0
    for k, (A, B, C) in data.items():
        res = check_cert([int(s) for s in k.split("-")], A, B, C)
        check(res is not None, "certificate fails: " + k)
        total += res[0]
    print(f"all {len(data)} certificates pass in G_g (D a function of (X,Z,B,C), exact support); {total} source assignments")
    # negative control: break one certificate
    k0 = next(iter(data))
    A, B, C = json.loads(json.dumps(data[k0]))
    B[0][0] ^= 1
    check(check_cert([int(s) for s in k0.split("-")], A, B, C) is None, "mutant not caught")
    print("negative control (one B-table bit flipped) rejected")
    n = lift_test(data, keysets, random.Random(10), 300)
    print(f"lifting: {n} random original supports (|A|<=6, |D|<=3, no common B) realized exactly in G_g via orbit map + lift")
    print("ALL THM10 CHECKS PASSED")


if __name__ == "__main__":
    main()
