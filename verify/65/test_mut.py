"""Audit 65 mutation tests: each mutation breaks one rule of Report 63; the
checker (support equality only, non-strict) must reject it on some inputs."""
import random
import time

from construct import CheckError, run_gg
from test_gg import gh_empty_outer, make, multi_bad, ungr

MUTS = ["A_noblock", "A_nomark", "B_noavoid", "C_noprefer", "D_noblock", "D_order",
        "fill_any", "no_target_block", "U_noint", "no_wild", "i0_ungrounded"]


def main():
    rng = random.Random(6565)
    pool = []
    for _ in range(120):
        pool.append(make(rng, rng.randint(3, 7), rng.randint(2, 4), rng.randint(2, 4), 1,
                         p_anchor=0.5, dmode="A", kmaxC=2))
    for _ in range(60):
        pool.append(multi_bad(rng))
        pool.append(ungr(rng))
        pool.append(gh_empty_outer(rng))
    T0 = time.time()
    res = {}
    for m in MUTS:
        caught = 0
        for k, S in enumerate(pool):
            hit = False
            for s in range(3):
                try:
                    ok, n, K = run_gg(S, random.Random(1000 * k + s), mut=frozenset([m]),
                                      cycle=False, strict=False)
                    hit = hit or not ok
                except CheckError:
                    hit = True  # construction itself breaks (e.g. empty state list)
                if hit:
                    break
            caught += hit
        res[m] = caught
        print(f"{m}: rejected on {caught}/{len(pool)} supports  t={time.time() - T0:.0f}s", flush=True)
    # unmutated baseline on the same pool must pass
    for k, S in enumerate(pool):
        run_gg(S, random.Random(k), strict=True)
    print("baseline pool passes strictly")
    print("RESULT", res)


if __name__ == "__main__":
    main()
