"""Independent quotient-kernel replay of the stationary swap ledgers.
The three-letter inequality is derived from the base certificate.
Does not import any verifier. Invoke from any directory with -B.
"""

from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache

base = Path(__file__).resolve().parent
# Each observation is a quotient of (Z/4)^n by its kernel, coordinatewise.
# rows in this file have *unsigned* coefficients, minus signs encoded by 3.
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@lru_cache(None)
def group(n):
    return frozenset(product(range(4), repeat=n))


@lru_cache(None)
def dot(v, x):
    assert len(v) <= len(x)
    return sum(int(a) * b for a, b in zip(v, x)) % 4


# derive each section list from successive tuples of parent draws
info = {}


def law(c, n, letters, swaps="", parent=None, fixed=None):
    first = []
    for l in letters.split():
        h = frozenset(x for x in group(n) if dot(l, x) == 0)
        h2 = frozenset(x for x in group(n) if dot(l, x) % 2 == 0)
        first.append((h, h2))
    info[c] = n, first, swaps.split("/"), parent, fixed


law("B", 3, "1 01 001", "1 001 01")
law("L", 4, "1 01 001 1001 0101 0011", "1 001 01 0001/1001 0101 0011 0003", "B", "31,301")
law(
    "M",
    5,
    "1 01 001 1001 0101 0011 10001 00101 01013",
    "10001 01 00101 00013 00003",
    "L",
    "01,301,1001",
)
law("E", 2, "1 01 11", "01 1/1 33")
law("S", 3, "1 01 11 001 101", "1 33 001/1 001 01", "E", "1")
rect = "1 01 11 001 101 1001 1101 1011"
law("G", 4, rect, "1001 01 001 0003/1 001 01 0001", "S", "01,001")
law(
    "R",
    5,
    rect + " 01001 00103 11001 10103 11011 10113",
    "1 01001 00103 0001 00003/1 001 01 0001 00003/1001 01 001 0003 00001/1 01 001 0001 03103",
    "G",
    "1,0001,011",
)
law("P", 5, rect + " 10001 00103 11001 10113", "10001 01 00103 00013 00003", "G", "01,101,1001")
law("T", 3, "1 01 001 13")
u = "1 01 001 13 1001 0101 0011"
law("U", 4, u, "03 3 0011 0003/1001 0101 0011 0003", "T", "13,103")
law("V", 5, u + " 10001 00101 01013 13001", "10001 01 00101 00013 00003", "U", "01,301,1001")


@lru_cache(None)
def recover(c, k):
    while True:
        a = k
        for l, l2 in info[c][1]:
            if k <= l2:
                k = k & l
        if a == k:
            return a


@lru_cache(None)
def obs(c, s):
    rows = s.split(",")
    return recover(
        c, frozenset(x for x in group(info[c][0]) if not any(dot(r, x) for r in rows))
    )


@lru_cache(None)
def key(c, k):
    n, _, swaps, p, fix = info[c]
    k = recover(c, k)
    if len(k) == 4**n:
        return None
    if c == "T" and (k == obs("T", "1") or k == obs("T", "01")):
        # either symmetric game or conditional orientation average
        return ("T", "marginal")
    q = [k]
    for h in q:
        for m in swaps:
            if not m:
                continue
            z = frozenset(tuple(dot(row, x) for row in m.split()) for x in h)
            assert len(z) == len(h)
            if z not in q:
                q.append(z)
    if p:
        back = {key(p, frozenset(x[:-1] for x in h)) for h in q if (0,) * (n - 1) + (1,) in h}
        if back:
            assert len(back) == 1
            return back.pop()
    return c, min(tuple(sorted(h)) for h in q)


def project(c, k, rows):
    return frozenset(x for x in group(info[c][0]) if tuple(dot(r, x) for r in rows) in k)


aux = [
    (-550, "1,01,001"),
    (275, "13,103"),
    (281, "1"),
    (281, "01"),
    (72, "13"),
    (-38, "1,01"),
    (272, "001"),
    (92, "133"),
    (-73, "222"),
    (67, "13,001"),
    (-67, "131"),
]
three = [
    (30, "1"),
    (18, "01"),
    (18, "001"),
    (-5, "1,01"),
    (-5, "1,001"),
    (6, "13"),
    (6, "103"),
    (-50, "1,01,001"),
    (12, "311"),
    (28, "13,103"),
]


def replay(lines, part):
    total = Counter()

    def put(c, x, w):
        k = key(c, x if isinstance(x, frozenset) else obs(c, x))
        if k:
            total[k] += w

    for line in lines:
        w, c, *r = line.split()
        w = int(w)
        if r == ["copy"]:
            n, _, _, p, f = info[c]
            put(c, frozenset([(0,) * n]), w)
            put(p, frozenset([(0,) * (n - 1)]), -2 * w)
            put(p, f, w)
            continue
        assert w > 0
        if r[0] in ("T", "A"):
            kind, forms, empty = r
            assert empty == "0"
            assert (kind, c, forms) in [("T", "U", "1,001,01"), ("A", "G", "101,1,3303")]
            for a, s in three if kind == "T" else aux:
                # raw kernel, no need to assume recoverability on source triple
                x = frozenset(z for z in group(3) if not any(dot(t, z) for t in s.split(",")))
                put(c, project(c, x, forms.split(",")), a * w)
            continue
        a, b = r
        x, y = obs(c, a), obs(c, b.lstrip("!"))
        put(c, x, w)
        if b.startswith("!"):
            assert x <= y
            put(c, y, -w)
        else:
            put(c, y, w)
            put(c, x & y, -w)
            # Quotient by sum of kernels is a common function of both.
            common = set(x)
            for j in y:
                if j in common:
                    continue
                layer = common.copy()
                for _ in range(3):
                    layer = {tuple((p + q) % 4 for p, q in zip(i, j)) for i in layer}
                    common.update(layer)
            common = frozenset(common)
            put(c, common, -w)
    if part == "stationary":
        for w, s in aux:
            put("T", s, -w)
    elif part == "base":
        for w, s in three:
            put("B", s, -w)
    else:
        put("E", "1", -2007148)
        put("E", "1,01", 1103138)
    assert not any(total.values()), [(k[0], v) for k, v in total.items() if v]
    print(part, len(lines), "rows checked")


if __name__ == "__main__":
    for part in ("base", "stationary", "game"):
        lines = (base / (part + ".ledger")).read_text().splitlines()
        assert lines[0] == ("2007148 1103138" if part == "game" else part)
        replay(lines[1:], part)
