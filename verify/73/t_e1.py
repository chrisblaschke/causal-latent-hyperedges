"""Audit 73, item E1: the 'implementation detail' of Report 66 line 56 read literally
(row case at ANY index where all Q_i labels agree with t) fails when the index is
grounded and the copied row is the protected row. Find a small explicit instance and
print one bad root tuple."""
import random
from core import Construction, check
from t_sec3 import gen_support, plan


def main():
    rng = random.Random(5)
    best = None
    for it in range(20000):
        S = gen_support(rng, 3, True, False)
        seed = rng.randrange(10 ** 9)
        p = plan(S, seed, "groundedrow", {"row_pick_protected"})
        if p is None:
            continue
        con = Construction(S, random.Random(seed + 1), mode="ge", rows_mode="cyclic", h=p["h"],
                           outer_rules=p["rules"], resv_fillers=p["fill"], row_case_index=p["rowi"],
                           mut={"row_pick_protected"})
        bad = None
        for y, row in enumerate(con.rows):
            if row["kind"] != "rowcase" or not row["pins"]:
                continue
            for z in range(len(con.cols)):
                a = con.kA(y, z)
                for w in con.X:
                    for v in con.X:
                        b = con.kB_ge(a, w, v)
                        c = con.kC(b, y, w)
                        if (a, b, c) not in con.fib:
                            bad = (row, con.cols[z], a, b, c, w, v)
                            break
                    if bad: break
                if bad: break
            if bad: break
        if bad and (best is None or len(S) < len(best[0])):
            best = (S, con, bad, p)
    check(best is not None, "no counterexample found")
    S, con, bad, p = best
    row, col, a, b, c, w, v = bad
    print("support (a,b,c,d):", sorted(S))
    print("h =", con.h, " grounded indices:", sorted(con.grounded), " outer rules:", p["rules"], " row index:", p["rowi"])
    print("copied row:", row)
    print("column:", {k: col[k] for k in ("kind", "block", "owner", "mark")})
    print(f"emitted A={a}, B={b}, C={c}: feasible tags R_A(B) = {sorted(con.R[a].get(b, set()))}")


if __name__ == "__main__":
    main()
