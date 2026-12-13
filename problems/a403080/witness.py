"""Enumerate every 6x6 perfect matching and reproduce the three-line witness.

This file does not import any formula, cut decomposition or transfer code.
"""
from collections import Counter
from fractions import Fraction


def boards(free):
    # A 36-bit set stores the unpaired vertices in row-major order.
    if not free:
        yield ()
        return
    first = (free & -free).bit_length() - 1
    i, j = divmod(first, 6)
    for p, q in ((i, j+1), (i+1, j), (i+1, j+1)):
        if p >= 6 or q >= 6:
            continue
        second = 6*p + q
        if free & (1 << second):
            rest = free ^ (1 << first) ^ (1 << second)
            for tail in boards(rest):
                yield ((i, j, p, q),) + tail


def classify(edges):
    marks = {d: set() for d in range(-5, 6, 2)}
    middle_to_center = set()
    for i, j, p, q in edges:
        if i != p and j != q:
            continue
        if (j-i) % 2 == 0:
            i, j, p, q = p, q, i, j
        position = min(i, j) + 1
        marks[j-i].add(position)
        if j-i == -1 and q == p:
            middle_to_center.add(position)
    fixed = {1, 2, 3}
    if marks[-1] != fixed or any(len(marks[d]) != 1 for d in (-5, 3, 5)):
        return None
    if any(len(marks[d]) != 1 and marks[d] != fixed for d in (-3, 1)):
        return None
    return len(marks[-3]), len(marks[1]), tuple(sorted(middle_to_center))


def main():
    counts = Counter(classify(m) for m in boards((1 << 36)-1))
    if sum(counts.values()) != 56568:
        raise AssertionError("Unexpected 6x6 total")
    print("All 56,568 matchings classified. Columns give routes 1, 2, 3, 123.")
    rows = []
    for left, right in ((1, 1), (3, 1), (1, 3), (3, 3)):
        row = [counts[left, right, r] for r in ((1,), (2,), (3,), (1, 2, 3))]
        rows.append(row)
        print(f"{left} and {right} marks: {row}  total {sum(row)}")
    base, left, right, both = rows
    naive = Fraction(sum(left)*sum(right), sum(base))
    split = [Fraction(x*y, z) for x, y, z in zip(left, right, base)]
    if naive != 165 or split != both or sum(both) != 164:
        raise AssertionError((naive, split, both))
    print(f"Using only the totals predicts {naive}. Splitting by route gives {sum(split)}.")


if __name__ == "__main__":
    main()
