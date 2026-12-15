"""Check short flips of pairings by direct enumeration, with no arrow model.

Run python -B problems/constraint-geometry/check_hexagons.py from the root.
The finite checks are separate from the general argument in the research note.
"""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement


def build_graph(tree, rings, ends, order):
    """Replace selected tree nodes by hexagons, subdivide every link once,
    and attach two new pendant edges at the specified nodes.
    Return the edges of H and, for each ring, its six edge indices in H.
    """
    edges, cycles, ports = [], {}, []
    vertex = 0
    for i in range(len(tree) + 1):
        if i in rings:
            cycles[i] = list(range(len(edges), len(edges) + 6))
            edges.extend((vertex + j, vertex + (j + 1) % 6) for j in range(6))
            ports.append(iter([vertex + j for j in order]))
            vertex += 6
        else:
            ports.append(iter([vertex] * 3))
            vertex += 1
    for u, v in tree:
        edges.extend([(next(ports[u]), vertex), (vertex, next(ports[v]))])
        vertex += 1
    for u in ends:
        edges.append((next(ports[u]), vertex))
        vertex += 1
    return edges, cycles


def matchings(edges):
    """Form L(H) from incidence and pair up all its vertices by backtracking.

    A mask bit is an edge of L(H), i.e. an unordered pair of incident edges
    of H. Only the unpaired set is memoized. Neither the predicted count nor
    the shape of the tree is used.
    """
    incident = {}
    for i, (u, v) in enumerate(edges):
        for t in (u, v):
            incident.setdefault(t, []).append(i)
    options = [[] for _ in edges]
    bits = {}
    for star in incident.values():
        for i, j in combinations(star, 2):
            assert (i, j) not in bits
            bit = bits[i, j] = 1 << len(bits)
            options[i].append((1 << j, bit))
            options[j].append((1 << i, bit))

    @cache
    def fill(rest):
        if rest == 0:
            return (0,)
        first = rest & -rest
        rest ^= first
        return tuple(bit | x for partner, bit in options[first.bit_length() - 1]
                     if rest & partner for x in fill(rest ^ partner))

    result = fill((1 << len(edges)) - 1)
    fill.cache_clear()
    assert len(result) == len(set(result))
    assert all(2 * mask.bit_count() == len(edges) for mask in result)
    return result, bits


def moves(states):
    """List neighbors for every state and all pair differences through size 8.

    A symmetric difference is a disjoint union of alternating even cycles
    of length at least 4. We verify that no size-4 differences occur. Thus
    a size-8 difference cannot consist of two disjoint 4-cycles either,
    since flipping just one would give another enumerated state.
    """
    nearby = [[] for _ in states]
    changes = [set() for _ in states]
    for i, a in enumerate(states):
        for j in range(i):
            delta = a ^ states[j]
            cost = delta.bit_count()
            assert cost >= 6
            if cost <= 8:
                changes[i].add(delta)
                changes[j].add(delta)
            if cost == 6:
                nearby[i].append(j)
                nearby[j].append(i)
    return nearby, changes


def components(nearby):
    sizes = []
    unseen = set(range(len(nearby)))
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            size += 1
            for j in nearby[stack.pop()]:
                if j in unseen:
                    unseen.remove(j)
                    stack.append(j)
        sizes.append(size)
    return sizes


def path(tree, start, end):
    if start == end:
        return {start}
    for i, (u, v) in enumerate(tree):
        if start in (u, v):
            tail = path(tree[:i] + tree[i+1:], v if u == start else u, end)
            if tail:
                return {start} | tail
    return set()


def check(tree, rings, ends, order):
    edges, cycles = build_graph(tree, rings, ends, order)
    states, bits = matchings(edges)
    adjacent, changes = moves(states)
    sizes = components(adjacent)

    # Compute the prediction only after measuring the actual components.
    locked = rings & path(tree, *ends)
    free = rings - locked
    case = tree, rings, ends, order
    assert len(states) == 2 ** len(rings), case
    assert sizes == [2 ** len(free)] * (2 ** len(locked)), case
    # Every movable hexagon should give its actual six-edge boundary in L(H).
    boundaries = {sum(bits[tuple(sorted((j, k)))] for j, k in zip(c, c[1:] + c[:1]))
                  for i, c in cycles.items() if i in free}
    for i, neighbors in enumerate(adjacent):
        assert {states[i] ^ states[j] for j in neighbors} == boundaries, case
    # Allowing eight edges should restore every missing direction. Check
    # directly that there are m disjoint XOR masks common to every state.
    basis = changes[0]
    assert len(basis) == len(rings) and all(d == basis for d in changes), case
    assert all(a & b == 0 for a, b in combinations(basis, 2)), case
    return len(states), len(sizes)


def tree_key(tree):
    """Canonical form by rooting at every vertex and sorting child forms."""
    adj = [[] for _ in range(len(tree) + 1)]
    for u, v in tree:
        adj[u].append(v)
        adj[v].append(u)

    def rooted(u, parent):
        return tuple(sorted(rooted(v, u) for v in adj[u] if v != parent))
    return min(rooted(u, None) for u in range(len(adj)))


def trees():
    # Removing a leaf from any tree produces a smaller tree. Attaching a
    # leaf in every possible place and deduplicating covers all shapes.
    current = [()]
    for n, expected in enumerate((1, 1, 1, 2, 3, 6, 11), 1):
        assert len(current) == expected
        yield from current
        if n < 7:
            larger = [t + ((i, n),) for t in current for i in range(n)]
            current = {tree_key(t): t for t in larger}.values()


def examples():
    # The two end junctions are plain vertices. Hold one pendant on the
    # left and move the other from the same junction to the far end.
    for m in range(1, 9):
        chain = tuple((i, i+1) for i in range(m+1))
        for other in (0, m+1):
            yield 'end junctions', chain, set(range(1, m+1)), (0, other)
    for tree in trees():
        n = len(tree) + 1
        for ends in combinations_with_replacement(range(n), 2):
            degree = Counter([t for pair in tree for t in pair] + list(ends))
            if max(degree.values()) > 6:
                continue
            yield 'all hexagons', tree, set(range(n)), ends
            if n <= 5:
                for mask in range(1, (1 << n) - 1):
                    rings = {i for i in range(n) if mask & (1 << i)}
                    if all(degree[i] <= 3 or i in rings for i in range(n)):
                        yield 'mixed trees', tree, rings, ends


def single_loop_costs(states, bits):
    """Count only differences that consist of one alternating cycle.

    Here multiple cycles of length four could fit under a larger budget,
    so the hexagon shortcut in moves() does not apply.
    """
    costs = [[] for _ in states]
    for i, j in combinations(range(len(states)), 2):
        delta = states[i] ^ states[j]
        adj = {}
        for (u, v), bit in bits.items():
            if delta & bit:
                adj.setdefault(u, []).append(v)
                adj.setdefault(v, []).append(u)
        assert all(len(neighbors) == 2 for neighbors in adj.values())
        seen = set()
        stack = [next(iter(adj))]
        while stack:
            u = stack.pop()
            if u not in seen:
                seen.add(u)
                stack.extend(adj[u])
        if len(seen) == len(adj):
            costs[i].append(len(seen))
            costs[j].append(len(seen))
    return [sorted(row) for row in costs]


def check_polygons():
    def polygon(n, offset=0):
        return [(offset + i, offset + (i+1) % n) for i in range(n)]

    singles = doubles = 0
    for n in range(3, 9):
        # Every pendant must be paired at its base. Try every subset of
        # polygon vertices with an even total number of edges.
        for a in range(n % 2, n+1, 2):
            for sites in combinations(range(n), a):
                edges = polygon(n) + [(i, n+i) for i in sites]
                states, bits = matchings(edges)
                assert len(states) == 2
                assert single_loop_costs(states, bits) == [[n+a]] * 2, (n, sites)
                singles += 1
        # Two polygons and one path. Each odd polygon needs one incoming
        # bridge. An even polygon needs none. Include the length-one path
        # where a single bridge has both endpoints on polygons.
        for m in range(3, 9):
            for distance in range(1, 5):
                if (n+m+distance) % 2:
                    continue
                path_nodes = [0, *range(n+m, n+m+distance-1), n]
                edges = polygon(n) + polygon(m, n) + list(zip(path_nodes, path_nodes[1:]))
                states, bits = matchings(edges)
                assert len(states) == 4
                costs = sorted([n + n % 2, m + m % 2])
                assert single_loop_costs(states, bits) == [costs] * 4, (n, m, distance)
                doubles += 1
    print(f'Polygon checks: {singles} with pendants, {doubles} linked pairs.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    totals = {}
    for label, tree, rings, ends in examples():
        for order in (range(6), (0, 3, 1, 4, 2, 5)):
            states, groups = check(tree, rings, ends, order)
            row = totals.setdefault(label, [0, 0, 0])
            row[0] += 1
            row[1] += states
            row[2] += groups
    for label, (cases, states, groups) in totals.items():
        print(f'{label}: {cases:,} cases, {states:,} matchings, {groups:,} components.')
    check_polygons()
