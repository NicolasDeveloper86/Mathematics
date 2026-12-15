"""Check the interval recoloring theorem against literal cell-by-cell moves.

Run with Python 3.10+ and assertions enabled. The oracle enumerates colorings
of the original cells, uses no contracted blocks, and compares all pairs.
The predicted partition uses anchor colors and invariants of the increments.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd


def cells(colors, allowed, active, end):
    """Enumerate all rows with the specified endpoints, one site at a time."""
    def extend(row):
        if len(row) > len(active):
            if row[-1] == end:
                yield row
            return
        for c in colors:
            if ((row[-1], c) in allowed if active[len(row)-1] else row[-1] == c):
                yield from extend(row + (c,))

    yield from extend((colors[0],))


def literal_components(rows, budget):
    """An edge exists iff a single legal interval can cover all differences."""
    neighbors = {x: [] for x in rows}
    for x, y in combinations(rows, 2):
        changed = [i for i in range(len(x)) if x[i] != y[i]]
        if changed[-1] - changed[0] < budget:
            neighbors[x].append(y)
            neighbors[y].append(x)
    unseen = set(rows)
    groups = set()
    while unseen:
        root = unseen.pop()
        found = {root}
        todo = [root]
        while todo:
            for y in neighbors[todo.pop()]:
                if y in unseen:
                    unseen.remove(y)
                    found.add(y)
                    todo.append(y)
        groups.add(frozenset(found))
    return groups


def predicted(rows, active, budget, invariant):
    """Cut at fixed or oversized blocks, then apply the segment criterion."""
    starts = [0] + [i+1 for i, moves in enumerate(active) if moves]
    stops = starts[1:] + [len(active)+1]
    anchors = [i for i in range(len(starts))
               if i in (0, len(starts)-1) or stops[i]-starts[i] > budget]
    spans = []
    for a, b in zip(anchors, anchors[1:]):
        capacity = max(j-i for i in range(a, b) for j in range(i+1, b+1)
                       if starts[j] - stops[i] <= budget)
        spans.append((a, b, capacity))
    groups = defaultdict(set)
    for row in rows:
        c = tuple(row[i] for i in starts)
        key = (tuple(c[i] for i in anchors),
               tuple(invariant(c[a:b+1], m) for a, b, m in spans))
        groups[key].add(row)
    return {frozenset(group) for group in groups.values()}


def cycle(q):
    colors = tuple(range(q))
    allowed = {(a, b) for a in colors for b in colors if (a-b) % q in (1, q-1)}

    def invariant(c, capacity):
        if capacity >= q // gcd(2, q):
            return None
        return sum((b-a) % q == 1 for a, b in zip(c, c[1:]))

    def count(d, end):
        return sum(comb(d, k) for k in range(d+1) if (2*k-d) % q == end)

    return colors, allowed, invariant, count


def abelian(moduli, steps):
    """Independent comparison with the graph of increment multiplicities."""
    colors = tuple(product(*(range(v) for v in moduli)))

    def diff(b, a):
        return tuple((v-u) % m for v, u, m in zip(b, a, moduli))

    allowed = {(x, y) for x in colors for y in colors if diff(y, x) in steps}

    @cache
    def labels(d, end, capacity):
        # Enumerate vectors by multisets, at fixed segment length and sum.
        vectors = set()
        for w in combinations_with_replacement(steps, d):
            total = tuple(sum(s[j] for s in w) % m for j, m in enumerate(moduli))
            if total == end:
                vectors.add(tuple(w.count(s) for s in steps))
        label = {v: v for v in vectors}
        for v, w in combinations(vectors, 2):
            if sum(abs(a-b) for a, b in zip(v, w)) <= 2*capacity:
                old, new = label[v], label[w]
                for u in vectors:
                    if label[u] == old:
                        label[u] = new
        return label

    def invariant(c, capacity):
        freq = Counter(diff(b, a) for a, b in zip(c, c[1:]))
        classes = labels(len(c)-1, diff(c[-1], c[0]), capacity)
        return classes[tuple(freq[s] for s in steps)]

    @cache
    def count(d, end):
        if d == 0:
            return int(end == colors[0])
        return sum(count(d-1, diff(end, step)) for step in steps)

    return colors, allowed, invariant, count


def exhaustive(model, maximum):
    colors, allowed, invariant, count = model
    totals = Counter()
    for n in range(1, maximum+1):
        for active in product((False, True), repeat=n-1):
            for end in colors:
                rows = list(cells(colors, allowed, active, end))
                assert len(rows) == count(sum(active), end), (active, end)
                totals['rows'] += len(rows)
                for budget in range(1, n+1):
                    actual = literal_components(rows, budget)
                    guess = predicted(rows, active, budget, invariant)
                    assert actual == guess, (active, end, budget, actual ^ guess)
                    totals['cases'] += 1
                    totals['nonempty'] += int(bool(rows))
                    totals['components'] += len(actual)
    return totals


def examples():
    colors, allowed, invariant, _ = cycle(3)

    def check(widths):
        active = tuple(i != 0 and j == 0 for i, size in enumerate(widths)
                       for j in range(size))[1:]
        rows = list(cells(colors, allowed, active, 0))
        groups = literal_components(rows, 2)
        assert groups == predicted(rows, active, 2, invariant)
        return groups

    for widths, sizes in [((1, 1, 1, 2, 2, 1), [10]), ((1, 1, 2, 1, 2, 1), [5, 5])]:
        groups = check(widths)
        assert sorted(map(len, groups)) == sizes
        # In each component every interior site varies along some legal move.
        for group in groups:
            assert all(len({row[i] for row in group}) >= 2 for i in range(1, 7))

    # Move just the equality on bond 3 to bond 4 in a longer row.
    before = check((1,) + (1, 2)*5 + (1,))
    after = check((1, 1, 1, 2, 2) + (1, 2)*3 + (1,))
    assert sorted(map(len, before)) == [11, 11, 330, 330]
    assert list(map(len, after)) == [682]
    for group in before | after:
        assert all(len({row[i] for row in group}) >= 2 for i in range(1, 16))

    for h in range(1, 5):
        connected = check((1, 1, 1) + (2,)*(2*h) + (1,))
        split = check((1,) + (1, 3)*h + (1, 1, 1))
        assert len(connected) == 1 and len(split) == 3**h
        assert sum(map(len, connected)) == sum(map(len, split)) == (2**(2*h+3)-2)//3


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    cycles = sum((exhaustive(cycle(q), 8) for q in range(3, 7)), Counter())
    print('Cycles q=3 through 6, lengths 1 through 8:', dict(cycles))
    groups = [abelian((2, 2), ((1, 0), (0, 1), (1, 1))),
              abelian((3, 3), ((1, 0), (0, 1), (1, 1), (2, 1)))]
    more = sum((exhaustive(group, 6) for group in groups), Counter())
    print('Two noncyclic groups, lengths 1 through 6:', dict(more))
    examples()
    print('Eight cells: 10 versus 5+5, all interior sites mobile.')
    print('Seventeen cells: 11+330+330+11 versus 682, all interior sites mobile.')
    print('One versus 3^h components checked for h=1 through 4.')
