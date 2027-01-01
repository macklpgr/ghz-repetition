"""Exact check using spans in the three entropy certificates. Standard library only."""

from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
# row dimension, forms determined by their doubles, symmetries, parent, fixed coordinates
rules = {
    "B": (3, "1 01 001", ["1 001 01"], None, None),
    "L": (
        4,
        "1 01 001 1001 0101 0011",
        ["1001 0101 0011 0003", "1 001 01 0001"],
        "B",
        "31,301",
    ),
    "M": (
        5,
        "1 01 001 1001 0101 0011 10001 00101 01013",
        ["10001 01 00101 00013 00003"],
        "L",
        "01,301,1001",
    ),
    "E": (2, "1 01 11", ["01 1", "1 33"], None, None),
    "S": (3, "1 01 11 001 101", ["1 001 01", "1 33 001"], "E", "1"),
    "G": (
        4,
        "1 01 11 001 101 1001 1101 1011",
        ["1 001 01 0001", "1001 01 001 0003"],
        "S",
        "01,001",
    ),
    "P": (
        5,
        "1 01 11 001 101 1001 1101 1011 10001 00103 11001 10113",
        ["10001 01 00103 00013 00003"],
        "G",
        "01,101,1001",
    ),
    "R": (
        5,
        "1 01 11 001 101 1001 1101 1011 01001 00103 11001 10103 11011 10113",
        [
            "1 01001 00103 0001 00003",
            "1 001 01 0001 00003",
            "1001 01 001 0003 00001",
            "1 01 001 0001 03103",
        ],
        "G",
        "1,0001,011",
    ),
    "T": (3, "1 01 001 31", [], None, None),
    "U": (
        4,
        "1 01 001 31 1001 0101 0011",
        ["1001 0101 0011 0003", "03 3 0011 0003"],
        "T",
        "31,301",
    ),
    "V": (
        5,
        "1 01 001 31 1001 0101 0011 10001 00101 01013 31003",
        ["10001 01 00101 00013 00003"],
        "U",
        "01,301,1001",
    ),
}
T = [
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


def parse(n, w):
    assert len(w) <= n and w and set(w) <= set("0123")
    return tuple(map(int, w.ljust(n, "0")))


def add(x, y):
    return tuple((a + b) % 4 for a, b in zip(x, y))


@lru_cache(None)
def trans(n, w, v):
    """Substitute a row list w for the arguments of the form v."""
    mat = [parse(n, s) for s in w.split()]
    assert len(v) == len(mat)
    return tuple(sum(a * b for a, b in zip(v, col)) % 4 for col in zip(*mat))


def close(l, rows):
    """Generate rows, also recovering each section form from its double."""
    n, letters, *_ = rules[l]
    forms = [parse(n, x) for x in letters.split()]
    s = {(0,) * n}
    todo = list(rows)
    while todo:
        x = todo.pop()
        assert len(x) == n
        if x in s:
            continue
        z = s.copy()
        for i in range(3):
            z = {add(y, x) for y in z}
            s.update(z)
        todo.extend(r for r in forms if r not in s and add(r, r) in s)
    return frozenset(s)


def read(l, words):
    return close(l, (parse(rules[l][0], w) for w in words.split(",")))


def top(l):
    return frozenset(product(range(4), repeat=rules[l][0]))


@lru_cache(None)
def key(l, s):
    """Choose one entropy variable per symmetry orbit, moving to a parent when possible."""
    n, _, swaps, p, _ = rules[l]
    if len(s) == 1:
        return "0"
    if l == "T" and s == read("T", "1"):
        s = read("T", "01")
    orbit = [s]
    parents = []
    for m in orbit:
        if p and all(r[-1] == 0 for r in m):
            parents.append(key(p, close(p, [r[:-1] for r in m])))
        for w in swaps:
            t = frozenset(trans(n, w, r) for r in m)
            assert len(t) == len(m)
            if t not in orbit:
                orbit.append(t)
    if parents:
        assert len(set(parents)) == 1
        return parents[0]
    return l, min(tuple(sorted(x)) for x in orbit)


A = [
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


def proof(path, terms=None):
    lines = Path(path).read_text().splitlines()
    game = path.name == "game.ledger"
    score = Counter()

    def change(l, s, v):
        if len(s) > 1:
            k = key(l, s)
            score[k] += v
            if terms is not None:
                terms[-1][k] += v

    for line in lines[1:]:
        if terms is not None:
            terms.append(Counter())
        w, l, *row = line.split()
        w = int(w)
        if row == ["copy"]:
            p, fix = rules[l][-2:]
            assert p
            change(l, top(l), w)
            change(p, top(p), -2 * w)
            change(p, read(p, fix), w)
            continue
        assert w > 0
        if row[0] == "A":
            assert game and l == "G" and row[1:] == ["101,1,3303", "0"]
            for q, name in A:
                change(
                    l,
                    close(l, [trans(4, "101 1 3303", parse(3, c)) for c in name.split(",")]),
                    q * w,
                )
            continue
        if row[0] == "T":
            assert l == "U" and row[2] == "0"
            mat = row[1].replace(",", " ")
            assert (row[0], mat) in [("T", "1 001 01")]
            for q, name in T:
                change(
                    l, close(l, [trans(4, mat, parse(3, c)) for c in name.split(",")]), q * w
                )
            continue
        u, v = row
        x = read(l, u)
        change(l, x, w)
        if v.startswith("!"):
            y = read(l, v[1:])
            assert y < x
            change(l, y, -w)
        else:
            y = read(l, v)
            change(l, y, w)
            change(l, x & y, -w)
            change(l, close(l, x | y), -w)
    if terms is not None:
        terms.append(Counter())
    if lines[0] == "base":
        for v, name in T:
            change("B", read("B", name), -v)
        assert not any(score.values()), {k: v for k, v in score.items() if v}
        print(path.name, len(lines) - 1, "lines OK")
        return
    if not game:
        assert lines[0] == "stationary"
        for v, name in A:
            change("T", read("T", name), -v)
        assert not any(score.values()), {k: v for k, v in score.items() if v}
        print(path.name, len(lines) - 1, "lines OK")
        return
    a, b = map(int, lines[0].split())
    assert a > 0 and b > 0
    change("E", top("E"), b)
    change("E", read("E", "1"), -a)
    assert not any(score.values()), {k: v for k, v in score.items() if v}
    q = Fraction(a, b)
    assert q == Fraction(1003574, 551569) and (a, b) == (2007148, 1103138)
    print(path.name, len(lines) - 1, "lines OK", q, 2 ** (float(q) - 2))


if __name__ == "__main__":
    for name in ("base.ledger", "stationary.ledger", "game.ledger"):
        proof(Path(__file__).with_name(name))
