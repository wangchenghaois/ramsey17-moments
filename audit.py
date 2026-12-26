"""Audit archived evidence and the K4 identity using exact integers only."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json

import crosscheck as cc
from verify import require

HERE = Path(__file__).resolve().parent
ROOT = HERE / "experiment"
EDGE = ROOT / "input/edges.csv"
V = range(4)
E = list(combinations(V, 2))
C = range(3)


def evidence():
    def load(name):
        return json.loads((HERE / "evidence" / (name + ".json")).read_bytes())
    raw = load("raw")
    require(raw["key"] == dict(edges_sha256=cc.sha(EDGE),
                                script_sha256=cc.sha(cc.__file__)), "input/source digest")
    review = cc.compare(raw["data"], ROOT)
    require(review["passed"] and review == load("review"), "full enumeration comparison")
    current = cc.tests(cc.load_graphs(EDGE))
    require(current["passed"] and json.loads(json.dumps(current)) == load("tests"),
            "small cases and mutations")
    for case, key, bad in zip(current["faults"], ("fixed", "diff", "mass"),
                              ([12, 18, 6], [-5]*6, 20), strict=True):
        require(case["mutated"][key] == bad, "mutation signature")
    print("Raw counts agree with all 484 entries. Fixtures and fault effects reproduced.")


def graphs():
    order = (0, 2, 5, 7, 1, 3, 4, 6, 8, 10, 13, 15, 9, 11, 12, 14)
    for flip, stored in enumerate(cc.load_graphs(EDGE)):
        def color(i, j):
            a, x = divmod(order.index(i), 4)
            b, y = divmod(order.index(j), 4)
            d = x ^ y
            if a == b:
                return (None, 0, 2, 1)[d]
            if a ^ b == 1:
                return d & 1
            if a ^ b == 2:
                return 2 * (d.bit_count() % 2)
            return 2 - ((d >> 1) ^ (flip and {a, b} == {0, 3}))
        require(all(color(*p) == c for p, c in stored.items()), "coordinate rule")
        for u, v in permutations(range(16), 2):
            t = color(u, v)
            cnt = Counter((color(u, w), color(w, v)) for w in range(16) if w not in (u, v))
            for i, j in product(C, repeat=2):
                want = 0 if i == j == t else 1 if len({i, j, t}) == 3 else 2
                require(cnt[i, j] == want, "intersection parameters")
        yield Counter(tuple(color(q[i], q[j]) for i, j in E)
                      for q in permutations(range(16), 4))


# Sparse polynomials in r,g,b. Coefficients can be negative.
def add(*args):
    result = Counter()
    for poly in args:
        result.update(poly)
    return {k: n for k, n in result.items() if n}


def mul(*args):
    result = {(0, 0, 0): 1}
    for poly in args:
        new = Counter()
        for (i, j, k), a in result.items():
            for (x, y, z), b in poly.items():
                new[i+x, j+y, k+z] += a*b
        result = {k: v for k, v in new.items() if v}
    return result


def scale(n, poly):
    return {k: n*v for k, v in poly.items() if n*v}


def polynomial():
    A, B = graphs()
    d = {w: B[w]-A[w] for w in product(C, repeat=6)}
    inc = [[e for e, pair in enumerate(E) if v in pair] for v in V]
    for w, n in d.items():
        for e in range(6):
            require(sum(d[w[:e]+(c,)+w[e+1:]] for c in C) == 0, "five-edge marginal")
        for tau in permutations(C):
            require(n == d[tuple(tau[i] for i in w)], "colour symmetry")
    for signs in product((-1, 1), repeat=6):
        phase = Counter()
        for w, n in d.items():
            phase[sum(s*c for s, c in zip(signs, w)) % 3] += n
        # Use omega^2 = -1 - omega. No rounding.
        j = sum(len({signs[e] for e in row}) == 1 for row in inc)
        want = 324*16 if j == 4 else ((-324 if j == 1 else 162)*16 if sum(signs) == 0 else 0)
        require((phase[0]-phase[2], phase[1]-phase[2]) == (want, 0), "Fourier coefficient")
    p = [{tuple(int(i == j) for i in C): 1} for j in C]
    s = add(*p)
    tensors = {}
    for i, j, k in product(C, repeat=3):
        tensors[i,j,k] = add(
            scale(i == j == k, mul(s, s, p[i])),
            scale(-(i == j), mul(s, p[i], p[k])),
            scale(-(i == k), mul(s, p[i], p[j])),
            scale(-(j == k), mul(s, p[j], p[i])),
            scale(2, mul(p[i], p[j], p[k])))
    # Four independent local tensors, using ordered quadruples throughout.
    lhs = add(*(scale(n, mul(*(tensors[tuple(w[e] for e in row)] for row in inc)))
                for w, n in d.items() if n))
    q = []
    for i in C:
        t = add(s, scale(-2, p[i]))
        q.append(add(mul(t, t), scale(2, mul(p[(i+1)%3], p[(i+2)%3]))))
    rhs = scale(24*16, mul(*p, *p, *q))
    require(lhs == rhs and len(lhs) == 22, "ordered K4 polynomial")
    print("Coordinates, 4320 intersection counts, 729 patterns, 64 phases and",
          len(lhs), "nonzero coefficients match.")


if __name__ == "__main__":
    evidence()
    polynomial()
