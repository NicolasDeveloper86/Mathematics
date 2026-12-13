"""Check the two largest diagonal-pair counts in OEIS A403080.

Run with Python 3.10+. No third-party packages, network or input files are needed.
    python verify_counts.py
    python verify_counts.py --patterns 7
The optional check can take several minutes. Use --patterns 4 for a quick run.
The first enumeration reads the original square row by row, with no assumptions
on optimality. The second uses only the cut parity bound to reach larger sizes
and to test the refined count for every individual odd diagonal. The optional
third check enforces each pattern directly on the square, including singletons.
"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from math import comb, factorial


def formulas(n):
    maximum_count = factorial(n - n % 2) * factorial(n + n % 2)
    numerator = 2 * n * (n - 1) * (2 * n + 5) * maximum_count
    assert numerator % 9 == 0
    return maximum_count, numerator // 9


def direct(n):
    """Find the full counting polynomial by scanning the original square.

    Encode a polynomial as its value at base 2**bits. No carries can occur.
    Each of 2*n*n pairs offers at most three choices at the first uncovered
    vertex, so even the total number of matchings is less than 2**(4*n*n).
    """
    w = 2 * n
    bits = 4 * n * n
    states = {0: 1}
    for index in range(w * w):
        row, col = divmod(index, w)
        choices = []
        if col + 1 < w:
            choices.append((1 << 1, 0))             # right
        if row + 1 < w:
            choices.append((1 << w, 0))             # down
            if col + 1 < w:
                choices.append((1 << (w + 1), bits))  # down and right
        nxt = defaultdict(int)
        for mask, polynomial in states.items():
            if mask & 1:
                nxt[mask >> 1] += polynomial
            else:
                for target, shift in choices:
                    if not mask & target:
                        nxt[(mask | target) >> 1] += polynomial << shift
        states = nxt
    number = states[0]
    coefficients = []
    while number:
        number, coefficient = divmod(number, 1 << bits)
        coefficients.append(coefficient)
    return coefficients


def diagonals(widths, limit):
    """Count all matchings with at most one odd line with multiple marks.

    A mark means the vertex participates in a horizontal or vertical pair.
    Positions are tracked by bit masks. At each cut, the crossing count
    is at least the parity of the prefix size. The optional excess budget
    speeds up the search for bigger boards.
    """
    states = {(0, 0, None): 1}
    prefix = 0
    for line, (w, following) in enumerate(zip(widths, widths[1:] + [0])):
        prefix += w
        minimum = prefix % 2
        nxt = defaultdict(int)
        for (mask, excess, special), count in states.items():
            def fill(pos, outgoing, used, marks):
                if pos == w:
                    assert used % 2 == minimum
                    label = special
                    if w % 2 and marks.bit_count() > 1:
                        if label is not None:
                            return
                        label = (line, marks)
                    nxt[outgoing, excess + used - minimum, label] += count
                    return
                if mask & (1 << pos):
                    fill(pos + 1, outgoing, used, marks)
                    return
                if pos + 1 < w and not mask & (1 << (pos + 1)):
                    fill(pos + 2, outgoing, used, marks)
                if excess + used < minimum + limit:
                    for target in (pos, pos + following - w):
                        if 0 <= target < following and not outgoing & (1 << target):
                            fill(pos + 1, outgoing | (1 << target),
                                 used + 1, marks | (1 << pos))

            fill(0, 0, 0, mask)
        states = nxt
    return states


def check_lines(widths, limit):
    counts = diagonals(widths, limit)
    top = counts.pop((0, 0, None))
    second = 0
    patterns = defaultdict(int)
    for (incoming, extra, (line, mask)), count in counts.items():
        assert incoming == 0 and widths[line] % 2 == 1
        r = (widths[line] + 1) // 2
        positions = [i + 1 for i in range(widths[line]) if mask & (1 << i)]
        assert len(positions) == extra + 1 and extra % 2 == 0
        assert all((p - i) % 2 == 0 for i, p in enumerate(positions, start=1))
        h = extra // 2
        assert count * r == 4**h * top
        patterns[line, h] += 1
        if h == 1:
            second += count
    for line in range(0, len(widths), 2):
        r = (widths[line] + 1) // 2
        for h in range(1, min(r, limit // 2 + 1)):
            assert patterns[line, h] == comb(r + h, 2*h + 1)
    return top, second


def hole_sets(length, first=1):
    """List possible sets by removing a singleton or an adjacent pair."""
    if first > length:
        yield ()
        return
    for tail in hole_sets(length, first + 1):
        yield (first,) + tail
    if first < length:
        yield from hole_sets(length, first + 2)


def count_prescribed(side, line, holes):
    """Count matchings with the given grid-edge endpoints on one odd line.

    All other odd lines have a single grid-edge endpoint. Enforce this by
    allowing only odd positions there. Two consecutive endpoints would
    require opposite parities to leave an even number of cells between them.
    """
    moves = []
    for p in range(side * side):
        i, j = divmod(p, side)
        options = []
        for di, dj in ((0, 1), (1, 0), (1, 1)):
            a, b = i + di, j + dj
            if max(a, b) >= side:
                continue
            if di == dj:
                # A prescribed endpoint cannot belong to a diagonal pair.
                t = min(i, j) + 1
                if j - i == line and (t in holes or t + 1 in holes):
                    continue
            else:
                # Each grid edge has exactly one endpoint on an odd line.
                x, y = (i, j) if (i + j) % 2 else (a, b)
                t = min(x, y) + 1
                allowed = (t in holes) if y - x == line else (t % 2 == 1)
                if not allowed:
                    continue
            options.append(1 << (di * side + dj))
        moves.append(options)

    @lru_cache(None)
    def fill(p, mask):
        # Bit k records whether cell p+k is already covered, in row order.
        while mask & 1:
            p += 1
            mask >>= 1
        if p == side * side:
            return 1
        return sum(fill(p + 1, (mask | bit) >> 1)
                   for bit in moves[p] if not mask & bit)

    answer = fill(0, 0)
    fill.cache_clear()
    return answer


def check_prescriptions(n):
    top = factorial(n - n % 2) * factorial(n + n % 2)
    tested = 0
    for d in range(1 - 2*n, 2*n, 2):
        length = 2*n - abs(d)
        r = (length + 1) // 2
        for holes in hole_sets(length):
            h = (len(holes) - 1) // 2
            actual = count_prescribed(2*n, d, holes)
            if r * actual != 4**h * top:
                raise AssertionError((n, d, holes, actual))
            tested += 1
    return tested


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--patterns", type=int, default=0, metavar="N",
                        help="also test all prescribed patterns through board side 2N")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O so all checks are enabled.")
    print(" n    maximum count        two fewer diagonals       checks")
    for n in range(1, 13):
        widths = list(range(1, 2*n + 1)) + list(range(2*n - 1, 0, -1))
        limit = 2 * (n - 1) if n <= 5 else 2
        top, second = check_lines(widths, limit)
        assert (top, second) == formulas(n)
        checks = "line enumeration, local and global formulas"
        if n <= 6:
            coeffs = direct(n)
            assert len(coeffs) - 1 == 2*n*(n - 1)
            assert all(value == 0 for value in coeffs[1::2])
            assert (coeffs[-1], coeffs[-3] if n > 1 else 0) == (top, second)
            checks += ", full grid polynomial"
        print(f"{n:2} {top:19,} {second:28,}   {checks}")
    tested = 0
    for n in range(1, args.patterns + 1):
        tested += check_prescriptions(n)
        print(f"Through n = {n}, {tested:,} prescribed patterns passed.", flush=True)
