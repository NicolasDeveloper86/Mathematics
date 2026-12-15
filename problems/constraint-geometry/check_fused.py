"""Direct check of short-flip components for small fused polygons.

Run python -B problems/constraint-geometry/check_fused.py from the root.
Face numbers refer to order of construction. An input such as (4, (0, 1, 5))
starts with a square and glues a pentagon to side 1 of face 0 (zero-based).
"""
from collections import Counter, defaultdict
from itertools import combinations, product

from check_hexagons import matchings
from fused import component_counts, gates, evaluate


def patch(spec):
    faces = [list(range(spec[0]))]
    nxt = spec[0]
    for parent, side, width in spec[1:]:
        f = faces[parent]
        faces.append([f[side], f[(side+1) % len(f)], *range(nxt, nxt+width-2)])
        nxt += width-2
    edges, loops = [], []
    for face in faces:
        loop = []
        for u, v in zip(face, face[1:] + face[:1]):
            e = tuple(sorted((u, v)))
            if e not in edges:
                edges.append(e)
            loop.append(edges.index(e))
        loops.append(loop)
    return faces, edges, loops


def arrows(state, edges, bits):
    """Extract the endpoint of each edge used by the actual pairing."""
    heads = [None] * len(edges)
    for (i, j), bit in bits.items():
        if state & bit:
            u, = set(edges[i]) & set(edges[j])
            assert heads[i] is None and heads[j] is None
            heads[i] = heads[j] = u
    assert None not in heads
    return heads


def closure(x, costs):
    mobile = 0
    while True:
        old = mobile
        for j, table in enumerate(costs):
            if any(cost <= 6 and (x ^ y) & ~mobile == 0 for y, cost in enumerate(table)):
                mobile |= 1 << j
        if mobile == old:
            return mobile


def check(spec, tails):
    faces, edges, loops = patch(spec)
    core = len(edges)
    for site, length in tails:
        for _ in range(length):
            vertex = max(max(e) for e in edges) + 1
            edges.append((site, vertex))
            site = vertex
    assert max(Counter(u for e in edges for u in e).values()) <= 3
    assert len(edges) % 2 == 0
    # First enumerate pairings without using arrows. Two pairings differing
    # in 4 or 6 positions necessarily differ on one alternating cycle.
    states, bits = matchings(edges)
    n = len(faces)
    assert len(states) == 1 << n
    adjacent = [set() for _ in states]
    for i, j in combinations(range(len(states)), 2):
        if (states[i] ^ states[j]).bit_count() in (4, 6):
            adjacent[i].add(j)
            adjacent[j].add(i)

    # Label each observed orientation by the set of facial reversals
    # taking the first orientation to it, using symmetric differences.
    code = {0: 0}
    for j, loop in enumerate(loops):
        flip = sum(1 << i for i in loop)
        code.update({s ^ flip: x | (1 << j) for s, x in code.items()})
    heads = [arrows(s, edges, bits) for s in states]
    labels = [code[sum(1 << i for i, (u, v) in enumerate(zip(heads[0], h)) if u != v)]
              for h in heads]
    index = {x: i for i, x in enumerate(labels)}
    assert set(index) == set(range(1 << n))

    costs = []
    for j, (face, loop) in enumerate(zip(faces, loops)):
        table = []
        for x in range(1 << n):
            i, k = index[x], index[x ^ (1 << j)]
            cost = len(loop) + sum(u in face for e, u in enumerate(heads[i]) if e not in loop)
            assert cost == (states[i] ^ states[k]).bit_count()
            table.append(cost)
        for r, other in enumerate(loops):
            diffs = [table[x ^ (1 << r)] - table[x] for x in range(1 << n) if not x >> r & 1]
            if r == j or not set(loop).intersection(other):
                assert not any(diffs)
            assert min(diffs) >= 0 or max(diffs) <= 0
        costs.append(table)
    for i, x in enumerate(labels):
        assert adjacent[i] == {index[x ^ (1 << j)] for j in range(n) if costs[j][x] <= 6}

    # Measure actual components first. Compare the closure with the actual
    # changing bits at every state and check that the frozen signatures
    # predict exactly these sets, including components of unequal size.
    actual = []
    unseen = set(index)
    while unseen:
        root = unseen.pop()
        part = {root}
        queue = [root]
        for x in queue:
            for i in adjacent[index[x]]:
                y = labels[i]
                if y in unseen:
                    unseen.remove(y)
                    part.add(y)
                    queue.append(y)
        actual.append(part)
    predicted = defaultdict(set)
    for part in actual:
        first = next(iter(part))
        varying = 0
        for x in part:
            varying |= x ^ first
        for x in part:
            mobile = closure(x, costs)
            assert mobile == varying, (spec, tails, part, mobile)
            predicted[mobile, x & ~mobile].add(x)
    assert set(map(frozenset, actual)) == set(map(frozenset, predicted.values()))
    # The transfer calculation builds its own orientation from the patch.
    # It has no access to the pairing enumeration or the measured costs.
    counts = Counter(map(len, actual))
    assert counts == component_counts(faces, edges[core:])
    rules = gates(faces, edges[core:])
    assert evaluate(rules, 1) == len(actual)
    assert evaluate(rules, 2) == len(states)
    assert evaluate(rules, 4) == sum(len(part)**2 for part in actual)
    assert evaluate(rules, 0) == counts[1]
    return tuple(sorted(map(len, actual))), costs


def patches():
    # Chains. The shared side of each new face is side 0. Use side 2 or
    # the opposite side for its successor. Include branched examples too.
    for n in range(1, 5):
        for widths in product(range(4, 8), repeat=n):
            options = [sorted({2, w // 2}) for w in widths[1:-1]]
            for turns in product(*options):
                sides = (0,) + turns
                yield (widths[0],) + tuple((i, sides[i], w) for i, w in enumerate(widths[1:]))
    for widths in product(range(4, 8), repeat=3):
        yield (6,) + tuple((0, 2*i, w) for i, w in enumerate(widths))


def cases():
    for spec in patches():
        _, edges, _ = patch(spec)
        degree = Counter(u for e in edges for u in e)
        sites = sorted(u for u in degree if degree[u] == 2)
        if len(edges) % 2 == 0:
            yield spec, ()
            yield spec, ((sites[0], 2),)
            pairs = combinations(sites, 2) if len(spec) <= 2 else [(sites[0], sites[-1])]
            for u, v in pairs:
                yield spec, ((u, 1), (v, 1))
        else:
            for u in sites if len(spec) <= 2 else (sites[0], sites[-1]):
                yield spec, ((u, 1),)


def check_coupled_example():
    # A = (0,1,2,3,4), B = (0,1,5,6,7), C = (5,6,8,9,10,11).
    # Attach a new leaf at vertex 2 and another at vertex 11.
    # The first enumerated pairing fixes the zero of the three bits.
    spec = (5, (0, 0, 5), (1, 2, 6))
    tails = ((2, 1), (11, 1))
    sizes, costs = check(spec, tails)
    assert sizes == (1, 1, 2, 4)
    assert check(spec, ((2, 1), (7, 1)))[0] == (2, 2, 2, 2)
    for x in range(8):
        b, c = x >> 1 & 1, x >> 2 & 1
        assert [table[x] for table in costs] == [6 + 2*b, 6 + 2*c, 8]
    # At B=1, C=0, A can change only after B moves. Restore B afterward.
    x = 0b010
    for j in (1, 0, 1):
        assert costs[j][x] <= 6
        x ^= 1 << j
    assert x == 0b011


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    check_coupled_example()  # This example is also included in cases().
    tested = states = groups = coupled = unequal = 0
    for spec, tails in cases():
        sizes, costs = check(spec, tails)
        tested += 1
        states += sum(sizes)
        groups += len(sizes)
        coupled += any(min(table) <= 6 < max(table) for table in costs)
        unequal += min(sizes) != max(sizes)
    print(f'{tested:,} patches, {states:,} matchings, {groups:,} components.')
    print(f'{coupled:,} have state-dependent permissions, {unequal:,} have unequal sizes.')
