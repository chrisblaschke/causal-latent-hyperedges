"""Audit 73, observation O1: a further sufficient condition for G_e, found while
auditing Report 66 line 56. If some grounded index i at h has Q_i consisting only of
h-anchors ('pure' index), put every outer symbol's plain marked row at i. On that row
no symbol other than t can ever leave h, so C may serve t's own tag regardless of W,
and B(t) need avoid only V's diversion branch. Arbitrary C and D fibers, any |L_t| >= 2."""
import random
import multiprocessing as mp
from collections import Counter
from core import Construction, verify_ge, check, CheckError, problematic, old_ok
from t_sec3 import gen_support


def plan(S, seed):
    rng = random.Random(seed)
    pre = Construction(S, rng, mode="gg")
    probs = problematic(pre)
    if not probs:
        return None
    pure = [i for i in pre.grounded if all(pre.L[a] == {pre.h} for a in pre.Q[i])]
    if not pure:
        return None
    ung = [i for i in pre.I if i not in pre.grounded]
    resv_all = all(all(any(not (pre.L[p] & pre.L[t]) for p in pre.Q[i]) for i in ung) for t in probs)
    rules, rowi = {}, {}
    for t in pre.outer:
        if t in probs or rng.random() < 0.5:
            rules[t] = "pure"
            rowi[t] = rng.choice(pure)
        else:
            rules[t] = "old"
    return dict(rules=rules, rowi=rowi, h=pre.h, resv_all=resv_all)


def run(args):
    S, seed, mut = args
    p = plan(S, seed)
    if p is None:
        return ("skip", 0, False)
    rng = random.Random(seed + 1)
    try:
        con = Construction(S, rng, mode="ge", rows_mode=rng.choice(["cyclic", "product"]), h=p["h"],
                           outer_rules=p["rules"], row_case_index=p["rowi"], mut=mut)
        ok, gen, nerr, nt = verify_ge(con)
    except CheckError:
        return ("fail", 0, p["resv_all"])
    return ("ok" if ok else "fail", nt, p["resv_all"])


def main():
    pool = mp.Pool(4)
    for mut in [frozenset(), frozenset({"pure_no_override"}), frozenset({"row_avoid_w_not_v"})]:
        for nB in (3, 4):
            rng = random.Random(777 + nB)
            tasks = []
            while len(tasks) < 300:
                S = gen_support(rng, nB, rng.random() < 0.3, False)
                seed = rng.randrange(10 ** 9)
                if plan(S, seed) is not None:
                    tasks.append((S, seed, mut))
            res = pool.map(run, tasks, chunksize=2)
            c = Counter(r[0] for r in res)
            outside = sum(1 for r in res if not r[2])
            print(f"pure-index rule mut={sorted(mut)} |B|={nB}: {dict(c)} of {len(tasks)}; tuples={sum(r[1] for r in res)}; "
                  f"inputs where Report 66's reserved-column test fails for some problematic t: {outside}", flush=True)
            if not mut:
                check(c["ok"] == len(tasks), "pure rule failed")
    pool.close(); pool.join()


if __name__ == "__main__":
    main()
