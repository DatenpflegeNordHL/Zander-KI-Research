# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
"""Checks the examples of the article directly from the definitions.  Python 3.10+, no packages.

Usage: python3 check_examples.py
1. Block coloring of B_n for n = 4k-1 and k = 1, 2, 3: no monochromatic induced D_5, which colors
   are forked, the cost, and the loss of a set of each size (Examples 2.3 and 2.4).
2. The weights of Example 8.6, with exact fractions.
"""
from fractions import Fraction
from math import comb


def width(family):
    """Largest number of pairwise incomparable sets (Dilworth, bipartite matching)."""
    family = list(family)
    above = [[j for j, y in enumerate(family) if x != y and x & y == x] for x in family]
    match = [-1] * len(family)

    def augment(i, seen):
        for j in above[i]:
            if j not in seen:
                seen.add(j)
                if match[j] < 0 or augment(match[j], seen):
                    match[j] = i
                    return True
        return False

    return len(family) - sum(augment(i, set()) for i in range(len(family)))


def block_coloring(k):
    n = 4 * k - 1
    color = [x.bit_count() // 4 for x in range(1 << n)]
    # Permuting the points preserves the coloring, so one set of each size is enough.
    prefix = [(1 << size) - 1 for size in range(n + 1)]
    diamond = 0
    for size in range(n + 1):
        lower = prefix[size]
        for top in prefix[size + 1:]:
            if color[top] == color[lower]:
                between = [x for x in range(1 << n) if lower & x == lower and x & top == x
                           and x not in (lower, top) and color[x] == color[lower]]
                diamond = max(diamond, width(between))
    forked = set()
    for top in prefix:
        b = color[top]
        # Six sets of one size are already incomparable; the width is only needed otherwise.
        below = [x for x in range(1 << n) if x & top == x and x != top and color[x] == b]
        sizes = [sum(x.bit_count() == r for x in below) for r in range(n + 1)]
        if max(sizes) >= 6 or width(below) >= 6:
            forked.add(b)
    used = set(color)
    cost = len(used) + len(forked)
    loss = []
    for a in prefix[1:]:
        dead = used - {color[x] for x in range(1 << n) if x & a == a}
        paid = {b for b in forked if any(color[x] == b and x & a == x for x in range(1 << n))}
        loss.append(len(dead) + len(paid))
    return n, diamond, forked, cost, loss


for k in (1, 2, 3):
    n, diamond, forked, cost, loss = block_coloring(k)
    assert diamond <= 3 and cost == 2 * k - 1 and n == 2 * cost + 1 and loss[:3] == [0, 0, 0]
    assert k == 1 or loss[3] == 2
    print(f"k = {k}: B_{n}, at most {diamond} incomparable sets between two sets of one color, "
          f"forked colors {sorted(forked)}, cost {cost}, loss by size {loss}")

d, w = 12, [0, 0, 1, 3, 1, 2, 2, 2, 1, 2, 3, 0, 0]


def price(i, j):
    return sum(w[r] * min(Fraction(1), Fraction(5, comb(j - i, r - i))) for r in range(i, j + 1))


common, low, up = price(0, d), max(price(0, j) for j in range(d + 1)), max(price(i, d) for i in range(d + 1))
total = 2 * common + 2 * low + up
assert (common, low, up) == (Fraction(437, 924), Fraction(61, 12), Fraction(11, 2)) and total < sum(w)
print(f"weights: sum {sum(w)}, bound {total} = {float(total):.3f}")
