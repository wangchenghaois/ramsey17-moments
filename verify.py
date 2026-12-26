"""Read-only check of the archived Ramsey data. Requires Python 3.10+."""
import csv
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "experiment"
DIRECT = ROOT / "results" / "direct"


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def read_csv(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def check_graphs():
    rows = read_csv(ROOT / "input" / "edges.csv")
    vertices = range(16)
    pairs = set(combinations(vertices, 2))
    require(len(rows) == 120, "edge count")
    counts = []
    for label in "AB":
        edges = {(int(row["i"]), int(row["j"])): row[label] for row in rows}
        require(edges.keys() == pairs, f"{label}: edge coverage")
        for v in vertices:
            colors = [c for pair, c in edges.items() if v in pair]
            require(all(colors.count(c) == 5 for c in "RGB"), f"{label}: degree at {v}")
        for triple in combinations(vertices, 3):
            require(len({edges[e] for e in combinations(triple, 2)}) > 1,
                    f"{label}: monochromatic triangle {triple}")
        counts.append(sum(
            all(len({edges[e] for e in combinations(group, 2) if v in e}) == 3
                for v in group)
            for group in combinations(vertices, 4)
        ))
    require(counts == [20, 4], "special K4 counts")
    print("Special K4 counts (A, B):", counts)
    return counts[0] - counts[1]


def check_moments(data, column, weights, h):
    hist = [[int(row[column]) for row in rows] for rows in data]
    total = sum(weights) ** 16
    require(all(min(row) >= 0 and sum(row) == total for row in hist), column + ": mass")
    diff = [b - a for a, b in zip(*hist)]
    probabilities = [F(x, sum(weights)) for x in weights]
    factors = [(1 - 2*x)**2 + 2*y*z for x, y, z in
               (probabilities[i:] + probabilities[:i] for i in range(3))]
    theory = 720 * h * prod(probabilities)**2 * prod(factors)
    if column == "weighted":
        table = read_csv(DIRECT / "moment_table.csv")
        require(len(table) == 6, "moment table length")
        require(sum(x != 0 for x in diff) == 21, "number of differing bins")
    deltas = []
    for k in range(1, 7):
        a, b = [sum(t**k * n for t, n in enumerate(row)) for row in hist]
        if k == 1:
            require(F(a, total) == 40 * sum(p*p for p in probabilities), "mean")
        if column == "weighted":
            keys = ("k", "denominator", "A_numerator", "B_numerator", "B_minus_A_numerator")
            require([int(table[k-1][key]) for key in keys] == [k, total, a, b, b-a],
                    f"moment table row {k}")
        delta = F(b - a, total)
        require(delta == (0 if k < 6 else theory), f"{column}: moment {k}")
        deltas.append(str(delta))
    sums = [sum(comb(t, k) * n for t, n in enumerate(diff)) for k in range(7)]
    require(sums[:6] == [0]*6 and F(720*sums[6], total) == theory, "binomial sums")
    print(column, "B - A:", ", ".join(deltas))


if __name__ == "__main__":
    h = check_graphs()
    data = [read_csv(DIRECT / f"{label}_distribution.csv") for label in "AB"]
    for rows in data:
        require([int(r["N"]) for r in rows] == list(range(121)), "distribution bins")
    check_moments(data, "weighted", (3, 2, 1), h)
    check_moments(data, "unweighted", (1, 1, 1), h)
