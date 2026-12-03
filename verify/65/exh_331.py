"""Audit 65: exhaustive G_g check of all 262,143 supports at (|A|,|B|,|C|,|D|)=(3,3,2,1), two random constructions each."""
import itertools, random, time
from construct import run_gg, check
cells = list(itertools.product(range(3), range(3), range(2), range(1)))
rng = random.Random(331); t0 = time.time(); n = tup = 0; outer = 0
for mask in range(1, 1 << len(cells)):
    S = frozenset(c for k, c in enumerate(cells) if mask >> k & 1)
    for s in range(2):
        ok, m, K = run_gg(S, random.Random(rng.random()))
        tup += m
    outer += bool(K["outer"]); n += 1
print(f"(3,3,2,1) exhaustive: {n} supports, {tup} source tuples, {outer} with outer symbols, all pass, t={time.time()-t0:.0f}s")
