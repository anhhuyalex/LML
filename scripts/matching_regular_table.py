#!/usr/bin/env python3
"""Numbers for Exercise 6.3 (c): matchings of a given size on random d-regular graphs.

Prints (i) the Bethe prediction of the entropy s(m) = lim (1/N) log #{matchings with m N edges}, from the
closed form proved in `MatchingBethe.lean` (lambda = x (1 + (d-1) x), m = (d/2) x / (1 + d x),
phi = (d/2) log(1 + (d-1) x) - (d/2 - 1) log(1 + d x), s = phi - m log lambda), and (ii) the exact
(1/N) log of the number of matchings with m N edges on random d-regular graphs with N vertices, by the
recursion  M(G) = M(G - v) + t * sum_{u ~ v} M(G - v - u)  on the matching polynomial.
Run: python3 scripts/matching_regular_table.py
"""
import math
import random
import sys
from functools import lru_cache


def bethe_entropy(d, m):
    """Bethe entropy per vertex at matching density m = (matching size)/N, 0 < m <= 1/2."""
    if abs(m - 0.5) < 1e-15:  # perfect matchings: the limit x -> infinity
        return (d - 1) / 2 * math.log(d - 1) - (d / 2 - 1) * math.log(d)
    x = 2 * m / (d * (1 - 2 * m))
    lam = x * (1 + (d - 1) * x)
    phi = d / 2 * math.log(1 + (d - 1) * x) - (d / 2 - 1) * math.log(1 + d * x)
    return phi - m * math.log(lam)


def random_regular_graph(n, d, rng):
    """Uniform simple d-regular graph on n vertices by the pairing model with rejection."""
    while True:
        points = [v for v in range(n) for _ in range(d)]
        rng.shuffle(points)
        edges = set()
        ok = True
        for i in range(0, len(points), 2):
            a, b = points[i], points[i + 1]
            if a == b or (min(a, b), max(a, b)) in edges:
                ok = False
                break
            edges.add((min(a, b), max(a, b)))
        if ok:
            return edges


def matching_counts(n, edges):
    """Coefficients c[k] = number of matchings with k edges (matching polynomial)."""
    nbr = [0] * n
    for a, b in edges:
        nbr[a] |= 1 << b
        nbr[b] |= 1 << a

    @lru_cache(maxsize=None)
    def poly(mask):
        if mask == 0:
            return (1,)
        v = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << v)
        res = list(poly(rest))
        nb = nbr[v] & rest
        while nb:
            u = (nb & -nb).bit_length() - 1
            nb &= nb - 1
            sub = poly(rest & ~(1 << u))
            if len(res) < len(sub) + 1:
                res.extend([0] * (len(sub) + 1 - len(res)))
            for k, c in enumerate(sub):
                res[k + 1] += c
        return tuple(res)

    return poly((1 << n) - 1)


def main():
    rng = random.Random(0)
    print("Bethe entropy s(m) per vertex")
    ms = [0.1, 0.2, 0.3, 0.4, 0.45, 0.5]
    print("  m      " + "  ".join(f"d={d}" for d in (3, 4, 5)))
    for m in ms:
        print(f"  {m:.2f}  " + "  ".join(f"{bethe_entropy(d, m):.4f}" for d in (3, 4, 5)))
    d = 3
    print(f"\nexact (1/N) log #matchings(m N) on random {d}-regular graphs, mean over 5 graphs, m = 1/4, 3/8, 1/2")
    sizes = [8, 16, 24, 32] if len(sys.argv) < 2 else [int(a) for a in sys.argv[1:]]
    for n in sizes:
        row = []
        for m in (0.25, 0.375, 0.5):
            k = round(m * n)
            vals = []
            for _ in range(5):
                c = matching_counts(n, random_regular_graph(n, d, rng))
                vals.append(math.log(c[k]) / n if k < len(c) and c[k] > 0 else float("nan"))
            row.append(sum(vals) / len(vals))
        print(f"  N={n}: " + "  ".join(f"{v:.4f}" for v in row))
    print("  Bethe: " + "  ".join(f"{bethe_entropy(d, m):.4f}" for m in (0.25, 0.375, 0.5)))


if __name__ == "__main__":
    main()
