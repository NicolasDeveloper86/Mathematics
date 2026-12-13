"""Compare published dimer moves with the constrained switch map, using actual edges.

Run python -B problems/a403080/verify_prior_art.py from the project root.
The only imported part of our proof project is the unweighted grid enumerator.
"""
from collections import Counter, defaultdict
from itertools import combinations

from verify_switches import boards


def collect(w):
    groups = defaultdict(list)
    total = 0
    for matching in boards(w, (1 << (w*w))-1):
        total += 1
        marks = defaultdict(dict)
        for a, b, i, j in matching:
            if a != i and b != j:
                continue
            for x, y, u, v in ((a, b, i, j), (i, j, a, b)):
                if (y-x) % 2:
                    marks[y-x][min(x, y)+1] = (v-u, min(u, v)+1)
        assert len(marks) == w
        extra = [d for d, entries in marks.items() if len(entries) > 1]
        if len(extra) != 1:
            continue
        d, = extra
        t = tuple(sorted(marks[d]))
        # Use the neighbor of larger offset consistently. The choice of side
        # complements the direction bits in some cases and preserves equality.
        bits = tuple(int(marks[d][u][0] == d+1) for u in t)
        groups[d, t].append((frozenset(matching), bits))
    return total, groups


def components(group):
    # The difference of matchings is a union of disjoint alternating cycles.
    # Minimum cycle length is four, hence a difference of size 4 or 6 is one cycle.
    adj = [set() for _ in group]
    for i, j in combinations(range(len(group)), 2):
        if len(group[i][0] ^ group[j][0]) in (4, 6):
            adj[i].add(j)
            adj[j].add(i)
    unseen = set(range(len(group)))
    while unseen:
        ids = {unseen.pop()}
        stack = list(ids)
        while stack:
            fresh = adj[stack.pop()] & unseen
            ids.update(fresh)
            stack.extend(fresh)
            unseen -= fresh
        yield ids


def run_parities(t, bits):
    out = []
    for j, x in enumerate(t):
        if j == 0 or x != t[j-1] + 1:
            out.append(0)
        out[-1] ^= bits[j]
    return tuple(out)


def extra_y(edges):
    # Only for d=-1 on the 6x6 board. Locate the edge from D_1 to D_0.
    (y,) = (x+1 for a, b, i, j in edges
            for x, y, u, v in ((a, b, i, j), (i, j, a, b))
            if x == y and v-u == 1)
    return y


def compare(group, route, other, y):
    # Choose identical edges outside D_{-2}, D_{-1} and D_0.
    def candidates(bits):
        for edges, b in group:
            if b == bits and extra_y(edges) == y:
                outside = frozenset((a, c, i, j) for a, c, i, j in edges
                                    if not (-2 <= c-a <= 0 and -2 <= j-i <= 0))
                yield outside, edges
    left, right = dict(candidates(route)), dict(candidates(other))
    assert left and left.keys() == right.keys()
    return {len(left[k] ^ right[k]) for k in left}


def check_six(groups):
    t = (1, 2, 5)
    g = groups[-1, t]
    assert compare(g, (1,0,0), (1,1,1), 1) == {10}
    assert compare(g, (0,1,0), (0,0,1), 6) == {8}
    assert sorted((len(block), {g[j][1][-1] for j in block})
                  for block in components(g)) == [(28, {0}), (36, {1})]
    print("6x6 marks 1,2,5: components 28 and 36. Differences of size 10 and 8 verified.")
    h = groups[-1, (1, 2, 3)]
    partners = Counter((u+1, v+1) for edges, _ in h for a, b, i, j in edges
                       for x, y, u, v in ((a, b, i, j), (i, j, a, b)) if (x,y)==(1,1))
    assert partners == {(1,1):20, (3,2):16, (3,3):12, (2,1):8, (1,2):8}
    rows = Counter((b, extra_y(edges)) for edges, b in h if extra_y(edges) in (2,3))
    assert rows == {((1,0,0),2):4, ((0,0,1),3):4, ((1,1,1),2):4, ((1,1,1),3):4}
    print("6x6 marks 1,2,3: partners of (2,2):", dict(partners))


def line_graph_count(r, longer, t, y):
    """Count via components of the two paths and rungs, with edge y removed."""
    a, b = (2*r, 2*r-2) if longer else (2*r-2, 2*r)
    delta = int(not longer)
    adj = {(side, j): set() for side, length in enumerate((a, b)) for j in range(length+1)}

    def add(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for side, length in enumerate((a, b)):
        for j in range(1, length+1):
            if side or j != y:
                add((side, j-1), (side, j))
    for p in t:
        add((0, p-delta), (1, p-1+delta))
    assert max(map(len, adj.values())) <= 3
    unseen = set(adj)
    count = 1
    while unseen:
        comp = {unseen.pop()}
        stack = list(comp)
        while stack:
            fresh = adj[stack.pop()] & unseen
            comp.update(fresh)
            stack.extend(fresh)
            unseen -= fresh
        m = sum(len(adj[v]) for v in comp) // 2
        if m % 2:
            return 0
        count *= 2 ** (m-len(comp)+1)
    return count


def direct_local(r, longer, t, y):
    """Independently match grid vertices after the far edge and fixed runs are removed.

    Use D_-1 for X. The adjacent lines D_0 and D_-2 have lengths 2r and 2r-2.
    """
    lines = ([(i,i) for i in range(2*r)], [(i+2,i) for i in range(2*r-2)])
    free = {(p,p-1) for p in t} | set(lines[0]) | set(lines[1])
    free.remove(lines[int(not longer)][y-1])

    def visit(s, edges):
        if not s:
            yield frozenset(edges)
            return
        x, z = min(s)
        options = {(x+1,z), (x,z+1)}
        if x-z != 1:  # On X, marks cannot pair to one another.
            options.add((x+1,z+1))
        for other in s & options:
            yield from visit(s-{(x,z), other}, edges + [((x,z), other)])

    active = set(lines[int(not longer)])
    marks = {(p,p-1) for p in t}
    for edges in visit(free, []):
        inward = {u for pair in edges for u, v in (pair, pair[::-1])
                  if u in marks and v in active}
        yield tuple(int((p,p-1) in inward) for p in t), edges


def check_sharp(r, t, routes):
    for j, (q, p) in enumerate(zip(t, t[1:]), 1):
        y = 1 if j % 2 else 2*r
        left = routes[y, tuple(int(v == q) for v in t)]
        right = routes[y, tuple(int(v == p) for v in t)]
        diff = left ^ right
        assert len(diff) == 2*(p-q)+2
        # Verify that the symmetric difference is one cycle.
        seen = {next(iter(diff))[0]}
        while True:
            more = {v for edge in diff if seen.intersection(edge) for v in edge} - seen
            if not more:
                break
            seen.update(more)
        assert len(seen) == len(diff)


def check_reduction():
    cases = 0
    for r in range(1, 7):
        for longer in (True, False):
            a = 2*r if longer else 2*r-2
            if not a:
                continue
            for h in range(r):
                for t in combinations(range(1, 2*r), 2*h+1):
                    if any((v-i) % 2 for i, v in enumerate(t, 1)):
                        continue
                    counts, routes = [], {}
                    for y in range(1, a+1):
                        fillings = list(direct_local(r, longer, t, y))
                        actual = len(fillings)
                        for bits, edges in fillings:
                            assert (y, bits) not in routes
                            routes[y, bits] = edges
                        if actual:
                            # The free rung bits in the spanning forest must
                            # distinguish all completions at this y.
                            lo, hi = t[0]-int(not longer), t[-1]-int(not longer)
                            free = slice(None,-1) if y <= lo else (
                                slice(1,None) if y > hi else slice(1,-1))
                            assert len({bits[free] for bits, _ in fillings}) == actual
                        assert actual == line_graph_count(r, longer, t, y), (r, longer, t, y)
                        counts.append(actual)
                        cases += 1
                    assert sum(counts) == (r + (1 if longer else -1)) * 4**h
                    if longer:
                        check_sharp(r, t, routes)
                    if (r, longer, t) == (5, True, (1,4,7)):
                        assert sorted(y for y, b in routes if b == (0,1,0)) == [1,3,6,8,10]
                    if (r, longer, t) == (3, True, (1,2,3)):
                        assert counts == [4,2,2,4,0,4]
                        print("6x6 local counts, ordered by attachment:", counts)
    print(f"{cases:,} fixed-attachment cases agree through line length 11.")


def check_grid(w, expected):
    total, groups = collect(w)
    assert total == expected
    for (_, t), group in groups.items():
        c = 1 + sum(v-u > 1 for u, v in zip(t, t[1:]))
        labels = set()
        for block in components(group):
            label, = {run_parities(t, group[i][1]) for i in block}
            labels.add(label)
        assert len(labels) == 2**(c-1)
    print(f"{w}x{w}: {total:,} matchings, {len(groups)} nontrivial one-line patterns.")
    if w == 6:
        check_six(groups)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable the checks.")
    check_grid(4, 56)
    check_grid(6, 56568)
    check_reduction()
