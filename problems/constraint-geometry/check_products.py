"""Check the single-window result for noncommuting permutation increments.

The two graphs share only the enumeration of legal configurations.
One graph uses literal differences between the expanded rows of cells.
The other rewrites any contiguous subword within an anchor segment when
its length fits that segment's largest capacity and the product is fixed.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product

from check_colors import literal_components


def multiply(x, y):
    """Function composition xy. An increment s takes the color x to xs."""
    return tuple(x[i] for i in y)


def conjugate(x, y):
    return multiply(multiply(x, y), tuple(x.index(i) for i in range(len(x))))


def stable(steps):
    return all(conjugate(x, y) in steps for x in steps for y in steps)


def widths(active):
    lengths = [1]
    for crosses in active:
        if crosses:
            lengths.append(1)
        else:
            lengths[-1] += 1
    return tuple(lengths)


def walks(lengths, steps):
    """Starting at the identity loses no cases by left translation."""
    start = tuple(range(len(steps[0])))
    rows = defaultdict(dict)
    for word in product(steps, repeat=len(lengths)-1):
        colors = [start]
        for step in word:
            colors.append(multiply(colors[-1], step))
        expanded = tuple(x for x, n in zip(colors, lengths) for _ in range(n))
        rows[colors[-1]][word] = expanded
    return rows


@cache
def substitutions(steps, length):
    """All words of this length grouped by their ordered product."""
    buckets = defaultdict(list)
    for w in product(steps, repeat=length):
        result = w[0]
        for x in w[1:]:
            result = multiply(result, x)
        buckets[result].append(w)
    return {w: bucket for bucket in buckets.values() for w in bucket}


def rewrites(rows, lengths, steps, budget):
    anchors = [i for i, size in enumerate(lengths)
               if i in (0, len(lengths)-1) or size > budget]
    allowed = []
    for a, b in zip(anchors, anchors[1:]):
        capacity = max(j-i for i in range(a, b) for j in range(i+1, b+1)
                       if sum(lengths[i+1:j]) <= budget)
        # The conjectured freedom to move a replacement away from the
        # window is exactly what we test. Single-step rewrites are trivial.
        for k in range(2, capacity+1):
            changes = substitutions(steps, k)
            for i in range(a, b-k+1):
                allowed.append((i, i+k, changes))
    unseen = set(rows)
    partition = set()
    while unseen:
        todo = [unseen.pop()]
        found = set()
        while todo:
            w = todo.pop()
            found.add(rows[w])
            for i, j, changes in allowed:
                for part in changes[w[i:j]]:
                    v = w[:i] + part + w[j:]
                    assert v in rows
                    if v in unseen:
                        unseen.remove(v)
                        todo.append(v)
        partition.add(frozenset(found))
    return partition


def check(lengths, steps, totals):
    for end, rows in walks(lengths, steps).items():
        totals['rows'] += len(rows)
        for budget in range(1, sum(lengths)+1):
            actual = literal_components(list(rows.values()), budget)
            predicted = rewrites(rows, lengths, steps, budget)
            assert actual == predicted, (lengths, end, budget, actual ^ predicted)
            totals['nonempty'] += 1
            totals['components'] += len(actual)


def transpositions(n):
    return tuple(p for p in permutations(range(n))
                 if sum(i != v for i, v in enumerate(p)) == 2)


def failure():
    # On points 1,2,3,4 the steps are (3 4) and (1 2 3).
    a, b = (0, 1, 3, 2), (1, 2, 0, 3)
    steps = (a, b)
    assert not stable(steps)
    for layout, expected in [((1, 1, 1, 2, 1), [1, 1]), ((1, 2, 1, 1, 1), [2])]:
        rows = walks(layout, steps)[multiply(a, b)]
        assert set(rows) == {(a, a, a, b), (a, b, a, a)}
        assert sorted(map(len, literal_components(list(rows.values()), 2))) == expected
        assert list(map(len, rewrites(rows, layout, steps, 2))) == [2]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    for steps in (transpositions(3), tuple(permutations(range(3)))[1:]):
        assert stable(steps)
        totals = Counter()
        for n in range(1, 7):
            for active in product((False, True), repeat=n-1):
                check(widths(active), steps, totals)
        print(f'S3, {len(steps)} increments, 1 through 6 cells:', dict(totals))
    totals = Counter()
    steps = transpositions(4)
    assert stable(steps)
    for layout in [(1, 1, 1, 2, 1), (1, 2, 1, 1, 1)]:
        check(layout, steps, totals)
    print('S4, all transpositions, two layouts:', dict(totals))
    failure()
    print('S4 without stability: one pair of words, 1+1 versus 2.')
