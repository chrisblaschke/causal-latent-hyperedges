"""Audit 65 driver for the G_e split-request construction (W at BC, V at BD)."""
import itertools
import random
import time

from construct import CheckError, build, check, ge_condition, run_ge
from test_gg import make

T0 = time.time()
TOT = {"supports": 0, "tuples": 0}


def size(S, cycle=True):
    K = build(S, random.Random(0), cycle=cycle)
    return len(K["rows"]) * len(K["cols"]) * len(K["X"]) ** 2, K


def go(S, rng, seeds=1):
    TOT["supports"] += 1
    for _ in range(seeds):
        ok, n, K = run_ge(S, random.Random(rng.random()), strict=True)
        TOT["tuples"] += n


def main():
    rng = random.Random(6566)
    # 1. exhaustive binary-B
    for dims in [(2, 2, 2, 1), (3, 2, 2, 1), (2, 2, 3, 1), (4, 2, 2, 1), (2, 2, 2, 2)]:
        cells = list(itertools.product(*(range(k) for k in dims)))
        cnt = 0
        for mask in range(1, 1 << len(cells)):
            go(frozenset(c for k, c in enumerate(cells) if mask >> k & 1), rng)
            cnt += 1
        print(f"Ge exhaustive binary-B {dims}: {cnt} ok  t={time.time() - T0:.0f}s", flush=True)
    # 2. random binary-B, large A and C
    cnt = 0
    for _ in range(800):
        S = make(rng, rng.randint(3, 10), 2, rng.randint(2, 5), rng.randint(1, 3),
                 p_anchor=rng.choice([0.2, 0.5]), dmode=rng.choice(["rand", "A"]), kmaxC=rng.choice([1, 2, 3]))
        n, K = size(S)
        if n <= 600000:
            go(S, rng, seeds=2)
            cnt += 1
    print(f"Ge random binary-B: {cnt} ok  t={time.time() - T0:.0f}s", flush=True)
    # 3. larger B where Report 63's sufficient condition holds (outer symbols present)
    st = {"cond_ok_with_outer": 0, "cond_ok_no_outer": 0, "cond_fail": 0, "stuck_seen": 0, "B>=3_with_outer": 0}
    for _ in range(3000):
        nB = rng.randint(3, 5)
        S = make(rng, rng.randint(3, 8), nB, rng.randint(2, 4), rng.randint(1, 2),
                 p_anchor=0.4, dmode=rng.choice(["rand", "A"]), kmaxC=2, Lsizes=rng.choice([2, 3, 4]))
        seed = rng.random()  # same seed => same h, injections, fillers as the run
        K = build(S, random.Random(seed), cycle=True)
        if len(K["rows"]) * len(K["cols"]) * len(K["X"]) ** 2 > 400000:
            continue
        if ge_condition(K):
            ok, n, K2 = run_ge(S, random.Random(seed), strict=True)
            check(K2["h"] == K["h"])
            TOT["supports"] += 1
            TOT["tuples"] += n
            key = "cond_ok_with_outer" if K["outer"] else "cond_ok_no_outer"
            st[key] += 1
            if K["outer"] and len(K["Bs"]) >= 3:
                st["B>=3_with_outer"] += 1
            if any(len(K["L"][t]) == 2 for t in K["outer"]):
                st["two_branch_outer_ok"] = st.get("two_branch_outer_ok", 0) + 1
        else:
            st["cond_fail"] += 1
            # sanity: the simulation (not the support) can then get stuck
            ok, n2, K2 = run_ge(S, random.Random(seed), strict=False)
            if not ok:
                st["stuck_seen"] += 1
    print(f"Ge larger B: {st}  t={time.time() - T0:.0f}s", flush=True)
    # 4. mutation: divert on W alone (drop W=V matching)
    caught = tried = 0
    for _ in range(200):
        S = make(rng, rng.randint(3, 6), 2, rng.randint(2, 3), 1, p_anchor=0.3, dmode="A", kmaxC=2)
        tried += 1
        ok, n, K = run_ge(S, random.Random(2), mut=frozenset(["B_nomatch"]), strict=False)
        caught += not ok
    print(f"Ge mutation B_nomatch rejected on {caught}/{tried}", flush=True)
    check(caught > 0)
    print("TOTAL", TOT)
    print("ALL PASS")


if __name__ == "__main__":
    main()
