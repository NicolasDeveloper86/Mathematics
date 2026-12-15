"""Check the rooted linear construction against single-site moves.

Use Python 3.10+ without -O. No imports from the other switch checkers.
Graphs and scopes are fixed before play, and the root and reference colors
do not depend on the starting state. A scope restricts which sites may move.
"""
from collections import Counter, deque
from itertools import product
from random import Random


def pieces(graph, vertices):
    left = set(vertices)
    while left:
        stack = [min(left)]
        part = set()
        while stack:
            v = stack.pop()
            if v in left:
                left.remove(v)
                part.add(v)
                stack.extend(graph[v])
        yield frozenset(part)


def replace(row, i, c):
    return row[:i] + (c,) + row[i+1:]


def helpful(gate, slot, q):
    """A local gate is the set of neighbor tuples for which it passes."""
    return {c for c in range(q) if all(replace(row, slot, c) in gate for row in gate)}


def check_distances(adj, part, k, totals):
    """Measure literal shortest paths independently of the root construction."""
    bound = (0, 1)[k] if k < 2 else 4*k-5
    for x in part:
        seen = {x}
        frontier = {x}
        d = 0
        while len(seen) < len(part):
            frontier = set().union(*(adj[y] for y in frontier)) - seen
            assert frontier and d < bound
            seen.update(frontier)
            d += 1
        totals["distinct_ordered_pairs"] += len(seen)-1


def check(graph, q, gates, totals, all_scopes=False, root_offset=0):
    sites = frozenset(range(len(graph)))
    blocks = list(pieces(graph, sites))
    roots = {b: sorted(b)[root_offset % len(b)] for b in blocks}
    branches, good, target = {}, {}, {}
    for b, r in roots.items():
        target[r] = root_offset % q
        for w in b:
            # Components always come from the original graph, even when
            # earlier choices have restricted the current recursive scope.
            branches[w] = tuple(pieces(graph, b - {w}))
            for branch in branches[w]:
                choices = set(range(q))
                for i in branch.intersection(graph[w]):
                    choices &= helpful(gates[i], graph[i].index(w), q)
                assert choices
                good[w, branch] = min(choices)
                if r in branch:
                    target[w] = good[w, branch]

    states = tuple(product(range(q), repeat=len(graph)))
    enabled = {x: {i for i in sites if tuple(x[v] for v in graph[i]) in gates[i]}
               for x in states}

    def mark(x, scope):
        # Search all enabling input rows. Do not consult good or target.
        seen = set()
        while True:
            added = {i for i in scope - seen
                     if any(all(v in seen or x[v] == c for v, c in zip(graph[i], row))
                            for row in gates[i])}
            if not added:
                return seen
            seen.update(added)

    def normalize(x, active):
        path = [x]

        def set_site(w, c):
            old = path[-1]
            assert w in enabled[old]
            if old[w] != c:
                path.append(replace(old, w, c))

        def visit(s, r):
            if not s:
                return
            start = len(path)
            assert s == mark(path[-1], s)
            w = min(s & enabled[path[-1]])
            last = set()
            for branch in branches[w]:
                part = s & branch
                if r in branch:
                    last = part
                elif part:
                    set_site(w, good[w, branch])
                    visit(part, r)
                    assert w in enabled[path[-1]]
            set_site(w, target[w])
            visit(last, r)
            assert all(path[-1][i] == target[i] for i in s)
            assert len(path) - start <= 2*len(s)-1

        for b, r in roots.items():
            visit(active & b, r)
        assert len(path)-1 <= max(0, 2*len(active)-1)
        return path

    scopes = [sites]
    if all_scopes:
        scopes = [frozenset(i for i in sites if mask >> i & 1)
                  for mask in range(1 << len(graph))]
    for scope in scopes:
        # Enumerate actual edges with the exterior held fixed, then take
        # components by search and compare with the normalization paths.
        adj = {x: {replace(x, i, c) for i in scope & enabled[x]
                   for c in range(q) if c != x[i]} for x in states}
        for part in pieces(adj, states):
            origin = min(part)
            moving = {i for i in sites if any(y[i] != origin[i] for y in part)}
            check_distances(adj, part, len(moving), totals)
            goal = tuple(target[i] if i in moving else origin[i] for i in range(len(graph)))
            assert goal in part
            for x in part:
                marked = mark(x, scope)
                assert marked == moving
                path = normalize(x, marked)
                assert path[-1] == goal
                assert all(v in adj[u] and u in adj[v] for u, v in zip(path, path[1:]))
                totals["starts"] += 1
                totals["moves"] += len(path)-1
            totals["groups"] += 1
    totals["networks"] += 1


def exhaustive_path(q):
    # Enumerate every gate with at least one helpful value per input.
    def choices(d):
        rows = list(product(range(q), repeat=d))
        for mask in range(1 << len(rows)):
            gate = {row for i, row in enumerate(rows) if mask >> i & 1}
            if all(helpful(gate, j, q) for j in range(d)):
                yield gate

    graph = [(1,), (0, 2), (1,)]
    totals = Counter()
    for gates in product(choices(1), choices(2), choices(1)):
        check(graph, q, gates, totals, all_scopes=(q == 2))
    return totals


def sampled():
    rng = Random(5317)
    totals = Counter()
    # A branching tree, two triangles meeting at a cut vertex, a square
    # with a tail, and a disconnected graph including an isolated site.
    for n, edges in ((6, "01 12 13 34 35"), (5, "01 12 20 23 34 42"),
                     (6, "01 12 23 30 34 45"), (6, "01 12 34")):
        graph = [set() for _ in range(n)]
        for u, v in edges.split():
            graph[int(u)].add(int(v))
            graph[int(v)].add(int(u))
        graph = [tuple(sorted(row)) for row in graph]
        sites = set(range(len(graph)))
        for j in range(12):
            preference = {}
            for w in sorted(sites):
                for branch in pieces(graph, sites - {w}):
                    c = rng.randrange(3)
                    for v in branch:
                        preference[w, v] = c
            gates = []
            for v, neighbors in enumerate(graph):
                rows = list(product(range(3), repeat=len(neighbors)))
                if j == 0:
                    # Feedback along every edge. The exact preferred tuple
                    # of neighbors is the only one allowing an update.
                    gate = {tuple(preference[w, v] for w in neighbors)}
                else:
                    gate = {row for row in rows if rng.randrange(5) == 0}
                    for i, w in enumerate(neighbors):
                        gate |= {replace(row, i, preference[w, v]) for row in gate}
                gates.append(gate)
            check(graph, 3, gates, totals, root_offset=j)
    return totals


def star_distance(m):
    """Breadth-first distance measured in actual moves on a star of m leaves.

    The center takes values 0 through m (or 2 if m=1), as do all leaves.
    Even leaf values other than X=0, Y=1 and H=2 are included in the search.
    """
    q = max(m+1, 3)
    start = (0,) + (0,)*m
    end = (0,) + (1,)*m
    todo = deque([(start, 0)])
    seen = {start}
    while todo:
        x, d = todo.popleft()
        if x == end:
            return d
        leaves = set(x[1:])
        for i in range(m+1):
            if i == 0:
                if not (leaves <= {0, 2} or leaves <= {1, 2}):
                    continue
            elif x[0] != i:
                continue
            for c in range(q):
                y = replace(x, i, c)
                if y not in seen:
                    seen.add(y)
                    todo.append((y, d+1))
    raise AssertionError("Star target unreachable")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    distances = [star_distance(k-1) for k in range(2, 10)]
    assert distances == [4*k-5 for k in range(2, 10)]
    print("Star distances for 2 through 9 sites:", distances, flush=True)
    print("Binary paths, all 8 scopes:", dict(exhaustive_path(2)))
    print("Ternary paths, full scope:", dict(exhaustive_path(3)))
    print("Sampled ternary networks, full scope:", dict(sampled()))
