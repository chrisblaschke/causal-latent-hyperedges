"""Sanity check of my own Theorem 10 implementation (G_g and binary-B G_e) before
using it as the core of the Section 1 lift and the Section 3 extensions."""
import random
import sys
from core import Construction, verify_gg, verify_ge, check


def rand_support(rng, nA, nB, nC, nD, density):
    cells = [(a, b, c, d) for a in range(nA) for b in range(nB) for c in range(nC) for d in range(nD)]
    while True:
        S = {e for e in cells if rng.random() < density}
        if S:
            return S


def main():
    rng = random.Random(7301)
    n_ok = n = tuples = 0
    for trial in range(1500):
        nA = rng.randint(1, 8); nB = rng.randint(1, 5); nC = rng.randint(1, 4); nD = rng.randint(1, 2)
        S = rand_support(rng, nA, nB, nC, nD, rng.choice([0.1, 0.2, 0.35, 0.6]))
        con = Construction(S, rng, mode="gg", rows_mode=rng.choice(["product", "cyclic"]))
        ok, gen, nerr, nt = verify_gg(con)
        check(ok, f"G_g failure on {sorted(S)} nerr={nerr}")
        n += 1; n_ok += ok; tuples += nt
    print(f"G_g core: {n_ok}/{n} supports pass, {tuples} root tuples")
    # binary-B G_e
    n_ok = n = tuples = 0
    for trial in range(400):
        nA = rng.randint(1, 5); nB = rng.randint(1, 2); nC = rng.randint(1, 3); nD = rng.randint(1, 2)
        S = rand_support(rng, nA, nB, nC, nD, rng.choice([0.15, 0.3, 0.5]))
        con = Construction(S, rng, mode="ge", rows_mode="cyclic")
        ok, gen, nerr, nt = verify_ge(con)
        check(ok, f"G_e binary failure {sorted(S)}")
        n += 1; n_ok += ok; tuples += nt
    print(f"G_e binary-B core: {n_ok}/{n} supports pass, {tuples} root tuples")
    # mutations on G_g must be caught sometimes
    for m in ["no_owner", "ignore_marks", "outer_no_avoid", "no_prefer_outside_U", "dec_skip_block",
              "free_blocked_filler", "no_bad_pin_block", "i0_ungrounded"]:
        caught = tot = 0
        for trial in range(300):
            nA = rng.randint(4, 8); nB = rng.randint(2, 4); nC = rng.randint(2, 4)
            S = rand_support(rng, nA, nB, nC, 1, rng.choice([0.2, 0.35]))
            try:
                con = Construction(S, rng, mode="gg", rows_mode="product", mut={m})
                ok, *_ = verify_gg(con)
            except Exception:
                ok = False
            tot += 1; caught += (not ok)
        print(f"mutation {m}: caught {caught}/{tot}")


if __name__ == "__main__":
    main()
