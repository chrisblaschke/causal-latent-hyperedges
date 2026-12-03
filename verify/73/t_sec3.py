"""Audit 73, Section 3: Report 66's two sufficient conditions for G_e.

(a) Arbitrary C and D fibers, reserved column for each problematic two-branch outer t:
    fillers at ungrounded i with L_p disjoint from L_t, h-anchors at grounded i,
    D decodes t on b in L_t in t's column before testing V, B(t) avoids W only.
(b) Deterministic tags: column case (fillers with no matching tag on shared t branches,
    D priority on (b, f(t,b))) and row case (copy an ordinary row at an ungrounded i
    where every Q_i label agrees with t on shared branches, keep its pins, C outputs
    f(t,b) at b in L_t regardless of W, B(t) avoids V only).
Every observed kernel gets only its parents; G_e roots Y,Z,W,V enumerated in full.
"""
import random
import zlib
import sys
import multiprocessing as mp
from collections import Counter
from core import Construction, verify_ge, check, CheckError, problematic, old_ok


def gen_support(rng, nB, det, deg2):
    nA = rng.randint(4, 7)
    nC = rng.randint(2, 3)
    dmode = rng.choice(["const", "arb", "A"])
    S = set()
    for a in range(nA):
        k = rng.choice([1, 1, 2, 2, 2, 3]) if not deg2 else rng.choice([1, 2, 2, 2])
        k = min(k, nB)
        Lb = rng.sample(range(nB), k)
        for b in Lb:
            if det:
                cs = [rng.randrange(nC)]
            else:
                cs = rng.sample(range(nC), rng.randint(1, nC))
            for c in cs:
                if dmode == "const":
                    ds = [0]
                elif dmode == "A":
                    ds = [a]
                else:
                    ds = rng.sample(range(3), rng.randint(1, 3))
                for d in ds:
                    S.add((a, b, c, d))
    return S


def agree_all(pre, t, i):
    for a in pre.Q[i]:
        for b in pre.L[a] & pre.L[t]:
            if pre.f(a, b) != pre.f(t, b):
                return False
    return True


def plan(S, seed, kind, mut=frozenset()):
    """Return (rules, resv_fillers, row_case_index, h, info) or None if out of scope."""
    rng = random.Random(seed)
    pre = Construction(S, rng, mode="gg")
    h = pre.h
    probs = problematic(pre)
    if not probs:
        return None
    ung = [i for i in pre.I if i not in pre.grounded]
    rules, fill, rowi = {}, {}, {}
    info = Counter()
    if kind == "resv":
        for t in pre.outer:
            ok = all(any(not (pre.L[p] & pre.L[t]) for p in pre.Q[i]) for i in ung)
            if t in probs:
                if not ok:
                    return None
                rules[t] = "resv"
            else:
                rules[t] = "resv" if (ok and rng.random() < 0.5) else "old"
            if rules[t] == "resv":
                if "resv_ordinary_fillers" in mut:
                    fill[t] = {i: sorted(pre.Q[i]) for i in ung}
                else:
                    fill[t] = {i: [p for p in pre.Q[i] if not (pre.L[p] & pre.L[t])] for i in ung}
                info["resv"] += 1
            check(rules[t] != "old" or old_ok(pre, t), "old rule used where it stalls")
        info["allgrounded"] += (not ung)
    else:  # deterministic tags
        for t in pre.outer:
            if t not in probs:
                rules[t] = "old"
                continue
            deg = all(len(pre.L[a] & pre.L[t]) <= 1 for a in pre.primary)
            if kind == "det" and not deg:
                return None
            colfill = {i: [a for a in pre.Q[i] if all(pre.f(a, b) != pre.f(t, b) for b in pre.L[a] & pre.L[t])] for i in ung}
            colok = all(colfill[i] for i in ung)
            rowidx = [i for i in ung if agree_all(pre, t, i)]
            if kind == "groundedrow":
                rowidx = [i for i in pre.grounded if agree_all(pre, t, i)]
                if not rowidx:
                    return None
                colok = False
            if deg and kind == "det":
                check(colok or rowidx, "theorem dichotomy failed: neither column nor row case")
            if not (colok or rowidx):
                return None
            if colok and rowidx:
                choice = rng.choice(["col", "row"])
            else:
                choice = "col" if colok else "row"
            rules[t] = choice
            if choice == "col":
                fill[t] = colfill
            else:
                rowi[t] = rng.choice(rowidx)
            info[choice] += 1
    return dict(rules=rules, fill=fill, rowi=rowi, h=h)


def run_one(args):
    S, seed, kind, mut = args
    try:
        p = plan(S, seed, kind, mut)
    except CheckError as e:
        return ("planfail", str(e), 0, Counter())
    if p is None:
        return ("skip", None, 0, Counter())
    rng = random.Random(seed + 1)
    try:
        con = Construction(S, rng, mode="ge", rows_mode=rng.choice(["cyclic", "product"]), h=p["h"],
                           outer_rules=p["rules"], resv_fillers=p["fill"], row_case_index=p["rowi"], mut=mut)
        ok, gen, nerr, nt = verify_ge(con)
    except CheckError as e:
        return ("fail", str(e), 0, Counter())
    # structural statistics of adversarial situations
    st = Counter()
    rules = p["rules"]
    st["row"] = sum(1 for r in rules.values() if r == "row")
    st["col"] = sum(1 for r in rules.values() if r in ("col", "resv"))
    if st["row"] and st["col"]:
        st["mixed_instances"] = 1
    for y, row in enumerate(con.rows):
        if row["kind"] != "rowcase":
            continue
        t2 = row["mark"]
        if row["pins"] and set(row["pins"]) & con.L[t2]:
            st["rowcase_pin_on_Lt"] += 1
        for z, col in enumerate(con.cols):
            a = con.kA(y, z)
            if col["block"] is not None and a == col["owner"] and next(iter(con.L[a])) in con.L[t2]:
                st["owner_on_copied_row_at_Lt"] += 1
            if col["mark"] is not None and col["mark"] != t2 and col.get("rule") in ("col", "resv"):
                t1 = col["mark"]
                if con.L[a] & con.L[t1] & con.L[t2] and a in con.flex_primary:
                    st["mixed_hazard_cells"] += 1
    return ("ok" if ok else "fail", None if ok else f"nerr={nerr} S={sorted(S)}", nt, st)


def batch(kind, nB, N, det, deg2, seed0, mut=frozenset(), pool=None, want=None):
    rng = random.Random(seed0)
    tasks = []
    attempts = 0
    # pre-filter cheaply in the parent so we get N in-scope inputs
    while len(tasks) < N and attempts < 200000:
        attempts += 1
        S = gen_support(rng, nB, det, deg2)
        seed = rng.randrange(10 ** 9)
        try:
            p = plan(S, seed, kind, mut)
        except CheckError:
            p = "x"
        if p is None:
            continue
        if want == "row" and p != "x" and "row" not in p["rules"].values():
            continue
        if want == "mixed" and p != "x" and not ("row" in p["rules"].values() and "col" in p["rules"].values()):
            continue
        tasks.append((S, seed, kind, frozenset(mut)))
    res = pool.map(run_one, tasks, chunksize=2)
    c = Counter(r[0] for r in res)
    tup = sum(r[2] for r in res)
    st = Counter()
    for r in res:
        st.update(r[3])
    fails = [r[1] for r in res if r[0] in ("fail", "planfail")]
    return c, tup, st, fails, len(tasks)


def main():
    pool = mp.Pool(4)
    total = 0
    print("== positive runs ==", flush=True)
    for (kind, det, deg2, want, N) in [("resv", False, False, None, 300), ("det", True, True, None, 300),
                                       ("det", True, False, None, 200), ("det", True, False, "row", 150),
                                       ("det", True, False, "mixed", 150), ("rowdetail", True, False, None, 150)]:
        for nB in (3, 4):
            c, tup, st, fails, n = batch(kind, nB, N, det, deg2, seed0=zlib.crc32(repr((kind, deg2, want, nB)).encode()), pool=pool, want=want)
            total += tup
            print(f"{kind:9s} deg2={deg2!s:5s} want={want!s:5s} |B|={nB}: {dict(c)} of {n}; tuples={tup}; stats={dict(st)}", flush=True)
            for f in fails[:3]:
                print("   FAIL:", f)
            check(not fails, "positive run failed")
    print("total (y,z,w,v) tuples in positive runs:", total, flush=True)

    print("== probes beyond the stated theorem ==", flush=True)
    for (kind, mut) in [("groundedrow", {"row_pick_plain"}), ("groundedrow", {"row_pick_protected"})]:
        for nB in (3, 4):
            c, tup, st, fails, n = batch(kind, nB, 150, True, False, seed0=991 + nB, mut=mut, pool=pool)
            print(f"{kind} {sorted(mut)} |B|={nB}: {dict(c)} of {n}", flush=True)

    print("== mutations (caught = generated support differs from S or an unreachable branch is hit) ==", flush=True)
    for (kind, det, deg2, want, mut) in [("resv", False, False, None, "no_priority"),
                                         ("resv", False, False, None, "col_avoid_v_not_w"),
                                         ("resv", False, False, None, "resv_ordinary_fillers"),
                                         ("resv", False, False, None, "resv_grounded_flexible"),
                                         ("det", True, False, None, "no_priority"),
                                         ("det", True, False, None, "col_avoid_v_not_w"),
                                         ("det", True, False, "row", "row_no_override"),
                                         ("det", True, False, "row", "row_drop_pins"),
                                         ("det", True, False, "row", "row_avoid_w_not_v")]:
        for nB in (3, 4):
            c, tup, st, fails, n = batch(kind, nB, 80, det, deg2, seed0=4242 + nB, mut={mut}, pool=pool, want=want)
            print(f"mutation {mut:24s} [{kind}] |B|={nB}: caught {c['fail'] + c['planfail']}/{n}", flush=True)
    pool.close()
    pool.join()


if __name__ == "__main__":
    main()
