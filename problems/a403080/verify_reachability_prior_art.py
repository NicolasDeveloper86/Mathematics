"""Direct board checks for REACHABILITY_PRIOR_ART.md, independent of Strip.label.

Run python -B problems/a403080/verify_reachability_prior_art.py with Python 3.10+.
"""
from collections import Counter
from itertools import combinations, groupby

from verify_short_flips import analyze


def conditional_key(w, d, marks, board):
    """Run parities, then the distinguished edge tests selected by those parities."""
    e = d + (1 if (w+d) % 4 == 1 else -1)
    delta = int(abs(e) > abs(d))
    targets = {}
    for i, j, k, l in board:
        if l-k == d:
            i, j, k, l = k, l, i, j
        if j-i == d and l-k == e:
            targets[min(i, j)+1] = min(k, l)+1

    key = []
    p = 0
    # t_i - i is constant on a run and increases at every gap.
    for _, group in groupby(enumerate(marks, 1), lambda item: item[1]-item[0]):
        run = list(group)
        i, t = run[0]
        q = t-delta
        after = p ^ (sum(x in targets for _, x in run) % 2)
        test = None
        if len(run) == 1 and p != after and p == q % 2:
            test = targets[t] == q
        if len(run) == 2 and p == 1-delta and after == delta:
            test = targets.get(t) == q if i % 2 else targets.get(t+1) == q+2
        key.append((after, test))
        p = after
    return tuple(key)


def boards(w, d, marks, save=False):
    """Compare keys both ways with components from raw cycle enumeration."""
    by_index, by_key, sample, all_boards = {}, {}, {}, []
    common, possible = {}, {}

    def visit(index, state, edges):
        key = conditional_key(w, d, marks, edges)
        assert by_index.setdefault(index, key) == key
        assert by_key.setdefault(key, index) == index
        if index not in common:
            common[index], possible[index] = set(edges), set()
        common[index].intersection_update(edges)
        possible[index].update(edges)
        if save:
            route, y = state
            tag = ''.join(map(str, route)), y
            # Take the lexicographically first full matching per local state.
            candidate = tuple(sorted(edges)), index
            sample[tag] = min(candidate, sample.get(tag, candidate))
            if w == 6:
                all_boards.append(edges)

    n, parts = analyze(w, marks, d, visit)
    assert len(by_key) == len(parts)
    for a, b in combinations(common, 2):
        assert common[a] - possible[b] or common[b] - possible[a]
    representatives = {tag: frozenset(edges) for tag, (edges, _) in sample.items()}
    groups = {tag: index for tag, (_, index) in sample.items()}
    return n, sorted(p.total() for p in parts), representatives, groups, all_boards


def triangle_components(eligible):
    """Allow all 4-cycles but only the perimeter of a side-two triangle at 6."""
    adj = {a: [] for a in eligible}
    for a, b in combinations(eligible, 2):
        diff = a ^ b
        if len(diff) == 6:
            vertices = {v for edge in diff for v in (edge[:2], edge[2:])}
            # Diagonal steps are (1,1), so use axes (1,0) and (0,-1).
            if not any(vertices == {(r+s*i, c-s*j) for i in range(3) for j in range(3-i)}
                       for r, c in vertices for s in (-1, 1)):
                continue
        elif len(diff) != 4:
            continue
        adj[a].append(b)
        adj[b].append(a)
    left, counts = set(eligible), []
    while left:
        queue = [left.pop()]
        for a in queue:
            for b in adj[a]:
                if b in left:
                    left.remove(b)
                    queue.append(b)
        counts.append(len(queue))
    return sorted(counts)


def signed_certificate(match, component, pairs):
    """The first difference is blocked but is the signed sum of the next three."""
    (u, v), *moves = pairs
    assert component[u] != component[v] and len(match[u] ^ match[v]) == 8
    assert all(component[a] == component[b] and len(match[a] ^ match[b]) == 6
               for a, b in moves)
    # Count edge multiplicities on the two sides without subtracting Counters.
    def total(tags):
        return Counter(edge for tag in tags for edge in match[tag])
    assert total([u] + [b for a, b in moves]) == total([v] + [a for a, b in moves])


def exchange(match):
    before, after = match['001', 6], match['010', 6]
    return before-after, after-before


def check_witnesses(examples):
    _, sizes, _, _, eligible = examples[6, (1, 2, 3)]
    assert sizes == [64] and triangle_components(eligible) == [4, 12, 16, 16, 16]

    _, sizes, blocked, groups, _ = examples[8, (1, 4, 5)]
    assert sizes == [48, 240, 288]
    signed_certificate(blocked, groups, [
        (('001', 6), ('010', 6)), (('001', 1), ('010', 1)),
        (('100', 2), ('111', 2)), (('111', 6), ('100', 6))])

    _, sizes, free, _, _ = examples[8, (3, 4, 5)]
    assert sizes == [576] and exchange(free) == exchange(blocked)
    path = [free[b, 6] for b in ('001', '111', '100', '010')]
    assert all(len(a ^ b) == 6 for a, b in zip(path, path[1:]))
    # Around the central lozenge, visit its four corners and four outer tips.
    loop = [(4, 3), (3, 3), (4, 4), (5, 5), (5, 4), (6, 4), (5, 3), (4, 2)]
    assert path[0] ^ path[-1] == {min(a, b)+max(a, b) for a, b in
                                zip(loop, loop[1:]+loop[:1])}

    _, sizes, gap, groups, _ = examples[10, (1, 4, 7)]
    assert len(sizes) == 5
    signed_certificate(gap, groups, [
        (('010', 3), ('010', 6)), (('001', 3), ('001', 5)),
        (('111', 5), ('111', 4)), (('100', 4), ('100', 6))])
    assert all(len(gap['010', y] ^ gap['010', z]) in (4, 6)
               for y, z in ((1, 3), (6, 8), (8, 10)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    tests = [(w, d, marks) for w in (2, 4, 6, 8) for d in range(1-w, w, 2)
             for m in range(1, w-abs(d)+1, 2)
             for marks in combinations(range(1, w-abs(d)+1), m)
             if all((t-i) % 2 == 0 for i, t in enumerate(marks, 1))]
    tests.append((10, -1, (1, 4, 7)))
    examples = {}
    count = parts = 0
    for w, d, marks in tests:
        save = d == -1 and (w, marks) in {
            (6, (1, 2, 3)), (8, (1, 4, 5)), (8, (3, 4, 5)), (10, (1, 4, 7))}
        result = boards(w, d, marks, save)
        count += result[0]
        parts += len(result[1])
        if save:
            examples[w, marks] = result
    assert (len(tests), count, parts) == (101, 92164, 153)
    check_witnesses(examples)
    print(f'Conditional key passed for {len(tests)} prescriptions, {count:,} boards, '
          f'{parts} components. Triangle, butterfly and both signed identities passed.')
