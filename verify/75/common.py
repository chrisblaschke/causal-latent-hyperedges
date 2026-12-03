"""Audit 75 shared helpers (independent of scratch/74). Exact sets/ints only."""


def check(cond, msg="check failed"):
    # survives python -O (no bare assert)
    if not cond:
        raise RuntimeError(msg)


# Report 74, Section 1 table: symbol -> {branch: word}
TABLE8 = {
    "x": {0: (0, 0, 0)},
    "y": {1: (0, 0, 0)},
    "H": {0: (0, 0, 1), 1: (0, 0, 1)},
    "F": {0: (0, 1, 0), 1: (1, 0, 0)},
    "G": {0: (0, 1, 1), 1: (1, 1, 0)},
}


def table_events(tab):
    return {(s, b, w) for s, d in tab.items() for b, w in d.items()}


def events_to_table(ev):
    tab = {}
    for s, b, w in ev:
        check(b not in tab.setdefault(s, {}), "table must be deterministic per (s,b)")
        tab[s][b] = w
    return tab


def first_diff(u, v):
    for i, (p, q) in enumerate(zip(u, v)):
        if p != q:
            return i
    return None
