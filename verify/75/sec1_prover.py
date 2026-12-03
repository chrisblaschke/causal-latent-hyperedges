"""Audit 75: mechanised replay of Report 74 Section 1 as an abstract measure-theoretic prover.

Every rule below is a lemma proved in Audit 75 Part 1.1 (valid over arbitrary measurable
hidden spaces, binary B, one root per receiver, deterministic word per (symbol, branch)).
Facts are "modulo null sets":
  null[i] (s,t)    : mu_i(P_i(s) & P_i(t)) = 0
  inc[i]  (u,a)    : P_i(u) subset P_i(a) a.e.   (u may be '*', the whole space: conull)
  qnull   (s,t,b)  : Q_b(s) & Q_b(t) null
  qpos    (s,t,b)  : Q_b(s) & Q_b(t) positive
  rel     (s,t)    : beta(s,U) == beta(t,U) a.s. ('same') or == 1 - ('opp')
Rules
  R1  qpos(s,t,b), first diff of words at i            => null_i(s,t)            [eq. (1)]
  R2  P_i(s)&P_i(t) known positive, first diff at i    => qnull(s,t,b)           [contrapositive]
  R3  qnull on both branches                           => rel opp
  R4  opp∘opp => same ; same∘opp => opp
  R5  forced(s)=b, (t,b) occurs => qpos ; same(s,t), (s,b) occurs => qpos
  R6  box rule over boxes prod_i C_i, C_i in {'*'} u {P_i(u)}: every symbol excluded => CONTRADICTION;
      exactly one survivor a => inc_i(C_i, a) for all i
  R7  inc transitive; inc(u,a) & null(a,t) => null(u,t); null(u,u) => CONTRADICTION ('*' null => CONTRADICTION)
Positive intersection P_i(s)&P_i(t): exists u (symbol) with inc(u,s) and inc(u,t) (reflexive inc(u,u)).
"""
import itertools
import sys

from common import TABLE8, check, first_diff, table_events


class Contradiction(Exception):
    pass


def prove(tab, m=3, allow=("R1", "R2", "R3", "R4", "R5", "R6inc"), trace=None):
    syms = sorted(tab)
    occurs = {(s, b) for s in syms for b in tab[s]}
    forced = {s: next(iter(tab[s])) for s in syms if len(tab[s]) == 1}
    for s in syms:
        check(set(tab[s]) <= {0, 1}, "binary B only")
    null = [set() for _ in range(m)]
    inc = [{(u, u) for u in syms} | {(u, "*") for u in syms + ["*"]} for _ in range(m)]
    qpos, qnull = set(), set()
    same, opp = {(s, s) for s in syms}, set()

    def log(*a):
        if trace is not None:
            trace.append(" ".join(map(str, a)))

    def add(st, item, why):
        if item not in st:
            st.add(item)
            log(why, item)
            return True
        return False

    def pos_inter(i, s, t):
        return any((u, s) in inc[i] and (u, t) in inc[i] for u in syms)

    changed = True
    while changed:
        changed = False
        # R5
        for s, t in itertools.permutations(syms, 2):
            for b in (0, 1):
                if (t, b) in occurs and forced.get(s) == b:
                    changed |= add(qpos, (s, t, b), "R5forced")
                    changed |= add(qpos, (t, s, b), "R5forced")
                if "R4" in allow and (s, t) in same and (s, b) in occurs:
                    changed |= add(qpos, (s, t, b), "R5same")
        # R1 / R2
        for s, t in itertools.permutations(syms, 2):
            for b in (0, 1):
                if (s, b) in occurs and (t, b) in occurs:
                    i = first_diff(tab[s][b], tab[t][b])
                    if i is None:
                        continue
                    if (s, t, b) in qpos:
                        changed |= add(null[i], (s, t), f"R1 b={b} i={i + 1}")
                        changed |= add(null[i], (t, s), f"R1 b={b} i={i + 1}")
                    if "R2" in allow and pos_inter(i, s, t):
                        if (s, t, b) in qpos:
                            raise Contradiction(f"qpos and positive P_{i + 1} for {s},{t}")
                        changed |= add(qnull, (s, t, b), f"R2 i={i + 1}")
        # R3 / R4
        if "R3" in allow:
            for s, t in itertools.permutations(syms, 2):
                if all(b in tab[s] and b in tab[t] for b in (0, 1)) and \
                        (s, t, 0) in qnull and (s, t, 1) in qnull:
                    changed |= add(opp, (s, t), "R3")
        if "R4" in allow:
            for s, t, u in itertools.permutations(syms, 3):
                if (s, t) in opp and (t, u) in opp:
                    changed |= add(same, (s, u), "R4oo")
                if (s, t) in same and (t, u) in opp:
                    changed |= add(opp, (s, u), "R4so")
            for s, t in list(same):
                changed |= add(same, (t, s), "R4sym")
            for s, t in list(opp):
                changed |= add(opp, (t, s), "R4sym")
        # R7
        for i in range(m):
            for (u, a) in list(inc[i]):
                for (a2, c) in list(inc[i]):
                    if a2 == a:
                        changed |= add(inc[i], (u, c), f"R7trans i={i + 1}")
                for (a2, t) in list(null[i]):
                    if a2 == a:
                        if u == "*" or u == t:
                            raise Contradiction(f"coordinate {i + 1}: P({u}) forced into null set with {t}")
                        changed |= add(null[i], (u, t), f"R7null i={i + 1}")
                        changed |= add(null[i], (t, u), f"R7null i={i + 1}")
            for (u, t) in null[i]:
                if u == t:
                    raise Contradiction(f"P_{i + 1}({u}) null")
        # R6
        for box in itertools.product(["*"] + syms, repeat=m):
            surv = [a for a in syms
                    if all(c == "*" or (c, a) not in null[i] for i, c in enumerate(box))]
            if not surv:
                raise Contradiction(f"box {box} excludes every symbol")
            if len(surv) == 1 and "R6inc" in allow:
                for i, c in enumerate(box):
                    changed |= add(inc[i], (c, surv[0]), f"R6 box={box}")
    return dict(null=null, inc=inc, same=same, opp=opp, qnull=qnull)


def run(tab, **kw):
    tr = []
    try:
        st = prove(tab, trace=tr, **kw)
        return False, tr, st
    except Contradiction as e:
        tr.append(f"CONTRADICTION: {e}")
        return True, tr, None


def main():
    # 1. table facts
    ev = table_events(TABLE8)
    check(len(ev) == 8 and len(TABLE8) == 5, "8 events / 5 symbols")
    print("events", sorted(ev))
    print("First differences (1-based receiver, common prefix):")
    fd = {}
    for b in (0, 1):
        ss = [s for s in sorted(TABLE8) if b in TABLE8[s]]
        for s, t in itertools.combinations(ss, 2):
            i = first_diff(TABLE8[s][b], TABLE8[t][b])
            fd[(s, t, b)] = i
            print(f"  b={b} {s}:{t} words {TABLE8[s][b]} {TABLE8[t][b]} -> i={i + 1} prefix={TABLE8[s][b][:i]}")
    # report's claimed separators
    claims = {("y", "F", 1): 0, ("y", "G", 1): 0, ("x", "F", 0): 1, ("x", "G", 0): 1,
              ("H", "x", 0): 2, ("H", "y", 1): 2, ("F", "G", 0): 2, ("F", "G", 1): 1,
              ("H", "F", 0): 1, ("H", "G", 0): 1, ("H", "F", 1): 0, ("H", "G", 1): 0}
    for (s, t, b), i in claims.items():
        key = (s, t, b) if (s, t, b) in fd else (t, s, b)
        check(fd[key] == i, f"first diff claim {(s, t, b)}")
    print("All 12 first-difference claims of Report 74 Section 1 confirmed.")

    # 2. full prover
    ok, tr, _ = run(TABLE8)
    check(ok, "full prover must derive a contradiction")
    print("\nFull prover on the 8-event table: CONTRADICTION derived. Key derivations:")
    for line in tr:
        if any(k in line for k in ("R1", "R3", "R4oo", "CONTRA")) or ("R6" in line and "'*'" in line and "('*'" in line):
            print("  ", line)

    # check the specific intermediate facts the report claims
    tr2 = []
    try:
        prove(TABLE8, trace=tr2)
    except Contradiction:
        pass
    joined = "\n".join(tr2)
    for frag in ["('*', 'H')"]:
        check(frag in joined, f"missing {frag}")
    check("R3 ('F', 'H')" in joined or "R3 ('H', 'F')" in joined, "F,H anti-sync derived")
    check("R3 ('G', 'H')" in joined or "R3 ('H', 'G')" in joined, "G,H anti-sync derived")
    check("R4oo ('F', 'G')" in joined or "R4oo ('G', 'F')" in joined, "F,G sync derived")

    # 3. Weaker rule sets must NOT suffice (report's remark at line 73)
    ok1, _, _ = run(TABLE8, allow=("R1",))
    check(not ok1, "single box with forced separators should not suffice")
    print("\nForced-pair separators + single-box exhaustion alone: no contradiction (as Report 74 line 73 says).")
    ok2, _, _ = run(TABLE8, allow=("R1", "R6inc"))
    print("Forced separators + conullness/inclusion, no branch synchronisation:", "contradiction" if ok2 else "no contradiction")
    check(not ok2, "sync step should be needed")
    ok3, _, _ = run(TABLE8, allow=("R1", "R2", "R3", "R4", "R5"))
    print("Branch sync but no box-inclusion rule:", "contradiction" if ok3 else "no contradiction")
    check(not ok3, "inclusion rule should be needed")

    # 4. single-event deletions: prover verdicts (SAT script gives the matching realizations)
    print("\nSingle-event deletions (prover):")
    for e in sorted(ev):
        sub = ev - {e}
        tab = {}
        for s, b, w in sub:
            tab.setdefault(s, {})[b] = w
        ok, _, _ = run(tab)
        print(f"  delete {e}: {'CONTRADICTION' if ok else 'no contradiction'}")
        check(not ok, "deletions should not be refuted (SAT finds realizations)")
    print("\nsec1_prover OK")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
