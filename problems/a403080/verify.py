"""Check new formulas with original grid edges. No network or packages required.

python verify.py                     # all two-line patterns through 8x8
python verify.py --rows 7 --pairs 4  # also count full polynomials through 14x14
"""
import argparse
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb

from counts import maximum, third, two_lines
from previous.verify_counts import direct

# Rows of Dawid Rylko's A403080, zero-based flattened indices 2,9,...,338.
# https://github.com/dawidrylko/lattice-dimers/blob/master/oeis/A403080/b403080.txt
PUBLISHED = {2: 36, 3: 4056, 4: 317792, 5: 34923648, 6: 3138462720,
             7: 430208271360, 8: 53105109442560, 9: 9486084051763200,
             10: 1588621396303872000}


def grid_count(n, prescribed):
    """Row-order enumeration of the graph, without using cut or tie formulas.

    An edge may use a prescribed vertex only in its specified direction class.
    Explicitly store which other odd lines have already seen a mark.
    """
    w = 2*n
    required = {d: set(marks) for d, marks in prescribed.items()}
    for d, marks in required.items():
        if d % 2 != 1 or abs(d) >= w or not all(1 <= t <= w-abs(d) for t in marks):
            raise ValueError("Specify only odd-length lines and positions on the board")
    other = {z: 1 << j for j, z in enumerate(range(1-w, w, 2)) if z not in required}
    all_seen = sum(other.values())
    moves = []
    for v in range(w*w):
        i, j = divmod(v, w)
        options = []
        for di, dj in ((0, 1), (1, 0), (1, 1)):
            p, q = i+di, j+dj
            if max(p, q) >= w:
                continue
            mark = 0
            for x, y in ((i, j), (p, q)):
                offset = y-x
                if offset in required:
                    if (min(x, y)+1 in required[offset]) != (di != dj):
                        break
                elif offset in other and di != dj:
                    mark = other[offset]
            else:
                options.append((1 << (di*w+dj), mark))
        moves.append(options)

    @cache
    def fill(v, used, seen):
        while used & 1:
            v, used = v+1, used >> 1
        if v == w*w:
            return int(seen == all_seen)
        return sum(fill(v+1, (used | bit) >> 1, seen | mark)
                   for bit, mark in moves[v] if not (used & bit or seen & mark))

    result = fill(0, 0, 0)
    fill.cache_clear()
    return result


def patterns(length, pos=1):
    """Build each list from single marks and adjacent unmarked pairs."""
    if pos > length:
        yield ()
        return
    for tail in patterns(length, pos+1):
        yield (pos,) + tail
    if pos < length:
        yield from patterns(length, pos+2)


def all_pairs(n):
    lines = {d: list(patterns(2*n-abs(d))) for d in range(1-2*n, 2*n, 2)}
    tested = 0
    for d, e in combinations(lines, 2):
        for a, b in product(lines[d], lines[e]):
            actual = grid_count(n, {d: a, e: b})
            value = two_lines(n, d, a, e, b)
            if actual != value or value != two_lines(n, e, b, d, a):
                raise AssertionError((n, d, a, e, b, actual, value))
            tested += 1
    return tested


def unsimplified(n):
    """Independent arithmetic check of all sums before polynomial simplification."""
    f = [Fraction(4*comb(r+1, 3), r) for r in range(1, n+1)] * 2
    total = sum(x*y for x, y in combinations(f, 2))
    total += 2*sum(Fraction(16*comb(r+2, 5), r) for r in range(1, n+1))
    total -= 4*sum(Fraction(comb(s+2, 4), s*(s+1)) for s in range(1, n))
    z = comb(n+1, 3)
    p = sum(comb(i, 2)**2 for i in range(1, n+1))
    q = sum(comb(i, 2)*comb(n+1-i, 2) for i in range(1, n+1))
    h = sum((n-b)**2*b for b in range(1, n))
    if n % 2:
        total += Fraction(8*(p+q) - h - z + 16*z*z, n*(n+1)) - Fraction(16*z*z, n*n)
    else:
        total += Fraction(2*(2*n-1)**2*(p-q) + (n*n-2*(n-1)**2)*h, (n*(n-1))**2)
    return total * maximum(n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=int, default=4, help="test every line pair through n")
    parser.add_argument("--rows", type=int, default=6, help="compute full polynomials through n")
    args = parser.parse_args()
    if args.pairs < 1 or args.rows < 2:
        parser.error("need --pairs >= 1 and --rows >= 2")
    for n in range(2, 101):
        if third(n) != unsimplified(n):
            raise AssertionError(("arithmetic", n))
    print("Unsimplified sums agree for n = 2..100.")
    for n, published in PUBLISHED.items():
        if third(n) != published:
            raise AssertionError(("published", n, published, third(n)))
    print("All nine published third entries agree for n = 2..10.")
    for b, expected in [((1, 2, 3), 88), ((1, 2, 5), 76)]:
        count = grid_count(3, {-1: (1, 2, 3), 1: b})
        if count != expected:
            raise AssertionError(("counterexample", b, count))
        print(f"6x6, D_-1 = (1, 2, 3), D_1 = {b}: {count} matchings")
    for n in range(2, args.rows+1):
        coeffs = direct(n)
        index = 2*n*(n-1)-4
        if len(coeffs) != index+5 or coeffs[index] != third(n):
            raise AssertionError(("polynomial", n, coeffs[index], third(n)))
        print(f"{2*n}x{2*n}: {coeffs[index]:,} with {index} diagonal edges")
    cases = 0
    for n in range(1, args.pairs+1):
        count = all_pairs(n)
        print(f"{2*n}x{2*n}: all {count:,} two-line prescriptions agree.", flush=True)
        cases += count
    print(f"Passed {cases:,} two-line tests.")


if __name__ == "__main__":
    main()
