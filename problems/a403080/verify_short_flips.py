"""Enumerate full prescribed 6x6 and 10x10 boards and their 4/6-cycle flip graphs.

No switch, parity-class or decomposition formula is used to build the graph.
Run python -B problems/a403080/verify_short_flips.py from the project root.
"""
from collections import Counter


def analyze(w, marks, offset=-1, visit=None):
    # Vertex numbers are row-major. Each candidate edge gets a unique bit.
    # Count vertices on the earlier diagonals to locate the odd cut.
    assert w >= 2 and w % 2 == 0 and offset % 2 and abs(offset) < w
    before = sum(w-abs(j) for j in range(1-w, offset))
    active = offset-1 if before % 2 else offset+1
    far = 2*active-offset
    edge_list = []
    adj = [dict() for _ in range(w*w)]
    choices = [[] for _ in adj]
    toward = {t: 0 for t in marks}
    attachment = {}
    edge_count = 0
    for v in range(w*w):
        i, j = divmod(v, w)
        for a, b in ((i, j+1), (i+1, j), (i+1, j+1)):
            if a >= w or b >= w:
                continue
            u = a*w+b
            used_line = 0
            bit = 1 << edge_count
            if a != i and b != j:
                t = min(i,j)+1
                if j-i == offset and (t in marks or t+1 in marks):
                    continue
            else:
                # Each crossing edge has a unique endpoint on an odd line.
                x, y, p, q = (i,j,a,b) if (j-i)%2 else (a,b,i,j)
                d, t = y-x, min(x,y)+1
                if d == offset:
                    if t not in marks:
                        continue
                    if q-p == active:
                        toward[t] |= bit
                else:
                    # A singleton leaves two even runs, so its position is odd.
                    if t%2 == 0:
                        continue
                    used_line = 1 << (d+w-1)
                    if d == far and q-p == active:
                        attachment[bit] = min(p,q)+1
            edge_count += 1
            edge_list.append((i,j,a,b))
            adj[v][u] = adj[u][v] = bit
            choices[v].append((1 << u, used_line, bit))

    def generate(free, used, edges):
        if not free:
            # An odd line cannot tile internally. The at-most-one check
            # therefore forces exactly one crossing on each other odd line.
            yield edges
            return
        first = free & -free
        for u, line, bit in choices[first.bit_length()-1]:
            if free & u and not used & line:
                yield from generate(free ^ first ^ u, used | line, edges | bit)

    pool = set(generate((1 << (w*w))-1, 0, 0))
    total = len(pool)

    def cycles(root, path, bits):
        v = path[-1]
        if len(path) in (4,6) and root in adj[v] and path[1] < v:
            yield bits | adj[v][root]
        if len(path) < 6:
            for u, bit in adj[v].items():
                if u > root and u not in path:
                    yield from cycles(root, path+(u,), bits | bit)

    # Each simple cycle is listed from its least vertex in one orientation.
    moves = [mask for v in range(w*w) for mask in cycles(v, (v,), 0)]
    parts = []
    while pool:
        todo = [pool.pop()]
        labels = Counter()
        while todo:
            board = todo.pop()
            route = ''.join(str(int(bool(board & toward[t]))) for t in marks)
            y, = (y for bit, y in attachment.items() if board & bit)
            labels[route, y] += 1
            if visit is not None:
                edges = frozenset(e for j,e in enumerate(edge_list) if board & (1 << j))
                visit(len(parts), (tuple(map(int, route)), y), edges)
            for mask in moves:
                # Membership certifies that the cycle alternates and the
                # result still satisfies the prescription.
                nxt = board ^ mask
                if nxt in pool:
                    pool.remove(nxt)
                    todo.append(nxt)
        parts.append(labels)
    return total, sorted(parts, key=lambda c: sorted(c))


def far_edges(size, sign, y):
    # On a neighboring line one vertex shorter or longer, the crossing
    # goes to its only odd-positioned neighbor. Pair every remaining run.
    t = y if y % 2 else y + sign
    yield ("cross", y, t)
    for j in range(1, t, 2):
        yield ("far", j)
    for j in range(t+1, size+sign, 2):
        yield ("far", j)


def check_intervals():
    from itertools import combinations
    from verify_prior_art import direct_local

    count = 0
    for r in range(1, 7):
        for longer in (True, False):
            size = 2*r if longer else 2*r-2
            if not size:
                continue
            for m in range(1, 2*r, 2):
                for marks in combinations(range(1, 2*r), m):
                    if any((p-j)%2 for j, p in enumerate(marks, 1)):
                        continue
                    routes = {}
                    for y in range(1, size+1):
                        for route, edges in direct_local(r, longer, marks, y):
                            by_y = routes.setdefault(route, {})
                            assert y not in by_y
                            by_y[y] = edges
                    for by_y in routes.values():
                        # If X is shorter than the active line, the far side
                        # can be shorter at the center or longer off center.
                        for sign in ((-1, 1) if longer else (-1,)):
                            states = {y: e.union(far_edges(size, sign, y))
                                      for y, e in by_y.items()}
                            for y, z in combinations(sorted(states), 2):
                                diff = len(states[y] ^ states[z])
                                if z-y > 2:
                                    assert diff >= 8
                                elif z == y+1 or y+1 not in states:
                                    assert diff in (4,6)
                                count += 1
    print(f"{count:,} local attachment comparisons through line length 11 passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    total, parts = analyze(6, (1,2,5))
    assert total == 64 and sorted(map(Counter.total, parts)) == [28,36]
    total, parts = analyze(10, (1,4,7))
    assert total == 13824
    print(f"10x10, marks 1,4,7: {total:,} matchings in {len(parts)} components.")
    expected = [
        ("001", (1,3,5,7,8,10)),
        ("010", (1,3)),
        ("010", (6,8,10)),
        ("100", (1,2,4,6,8,10)),
        ("111", (1,2,4,5,7,8,10)),
    ]
    assert len(parts) == len(expected)
    for part, (route, ys) in zip(parts, expected):
        assert part == Counter({(route,y):576 for y in ys})
        print(f"  {route} at {ys}: {part.total():,} matchings")
    check_intervals()
