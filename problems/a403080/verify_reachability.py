"""Check the two-way connectivity criterion and its constructive paths.

The reference graphs are built from actual edges, before computing labels.
Run from the project root with python -B problems/a403080/verify_reachability.py.
Add --extended to include prescriptions of length 11 in the strip tests.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from json import JSONDecoder
from pathlib import Path

from flip_boards import Problem
from reachability import Strip
from verify_prior_art import direct_local
from verify_short_flips import analyze, far_edges


def patterns(length):
    for m in range(1, length+1, 2):
        for marks in combinations(range(1, length+1), m):
            if all((p-i) % 2 == 0 for i, p in enumerate(marks, 1)):
                yield marks


def check_connected(width, shorter, marks, count):
    """Test the whole-graph corollary independently of label calculation."""
    if len(marks) == 1:
        split = shorter and 1 < marks[0] < width
        assert count == (2 if split else 1)
    elif marks[-1]-marks[0] == len(marks)-1:
        assert count == 1
    else:
        gaps = sum(b-a > 1 for a, b in zip(marks, marks[1:]))
        assert count >= 2**gaps


def local_masks(r, longer, marks, sign):
    """Enumerate fillings without using the rank formula. Constant edges cancel."""
    size = 2*r if longer else 2*r-2
    ids, masks = {}, {}
    for y in range(1, size+1):
        for route, edges in direct_local(r, longer, marks, y):
            edges = edges.union(far_edges(size, sign, y))
            mask = sum(1 << ids.setdefault(e, len(ids)) for e in edges)
            assert (route, y) not in masks
            masks[route, y] = mask
    return masks


def components(masks):
    # A symmetric difference of size four or six has just one cycle.
    states = list(masks)
    adj = [[] for _ in states]
    raw = list(masks.values())
    for i, a in enumerate(raw):
        for j in range(i):
            if (a ^ raw[j]).bit_count() in (4, 6):
                adj[i].append(j)
                adj[j].append(i)
    left = set(range(len(states)))
    while left:
        part = [left.pop()]
        for i in part:
            for j in adj[i]:
                if j in left:
                    left.remove(j)
                    part.append(j)
        yield [states[i] for i in part]


def check_strips(max_r):
    cases = states = comparisons = groups = steps = 0
    for r in range(1, max_r+1):
        for longer, sign in ((True, -1), (True, 1), (False, -1)):
            size = 2*r if longer else 2*r-2
            if size == 0:
                continue
            for marks in patterns(2*r-1):
                masks = local_masks(r, longer, marks, sign)
                strip = Strip(size, int(not longer), marks)
                seen = {}
                assert masks
                cases += 1
                states += len(masks)
                comparisons += len(masks)*(len(masks)-1)//2
                for part in components(masks):
                    groups += 1
                    root = part[0]
                    label = strip.label(root)
                    context = (r, longer, marks, sign, root)
                    assert label not in seen, (context, seen.get(label))
                    if seen:
                        assert strip.path(root, next(iter(seen.values()))) is None
                    seen[label] = root
                    for state in part:
                        assert strip.label(state) == label, (context, state)
                        path = strip.path(state, root)
                        assert path[0] == state and path[-1] == root
                        for a, b in zip(path, path[1:]):
                            assert (masks[a] ^ masks[b]).bit_count() in (4, 6), (context, a, b)
                            steps += 1
                check_connected(2*r-1, not longer, marks, len(seen))
    print(f"Local strips through X length {2*max_r-1}: {cases:,} cases, {states:,} states, "
          f"{comparisons:,} pairs, {groups:,} components, {steps:,} path steps.")


def check_board(w, d, marks):
    """Compare both directions of the label criterion on the whole grid."""
    problem = Problem(w, d, marks)
    labels, indices, first, last = {}, {}, {}, {}
    membership = {}

    def visit(index, state, edges):
        actual, outside = problem.extract(edges)
        assert actual == state
        assert problem.build(state, outside) == edges
        label = problem.strip.label(actual)
        assert labels.setdefault(index, label) == label, (w, d, marks, state)
        assert indices.setdefault(label, index) == index, (w, d, marks, state)
        first.setdefault(index, edges)
        last[index] = edges
        membership[edges] = index

    total, parts = analyze(w, marks, d, visit)
    assert total == len(membership) > 0 and len(parts) == len(labels)
    check_connected(w-abs(d), problem.delta, marks, len(parts))
    steps = 0
    for index, start in first.items():
        if index:
            assert problem.path(first[0], start) is None
        path = list(problem.path(start, last[index]))
        assert path[0] == start and path[-1] == last[index]
        for a, b in zip(path, path[1:]):
            assert membership[b] == index and len(a ^ b) in (4, 6)
            steps += 1

    if (w, d, marks) == (8, -1, (1, 4, 5)):
        assert sorted(map(Counter.total, parts)) == [48, 240, 288]
        # Same attachment, same parity in each run. Different components.
        assert not any(part['001', 6] and part['010', 6] for part in parts)
        assert all(any(part[b, 6] for part in parts) for b in ('001', '010'))
        assert [next(part.total() for part in parts if part[b, 6])
                for b in ('001', '010')] == [48, 288]
    if (w, d, marks) == (6, -1, (1, 2, 3)):
        # Fixed-route separation disappears. Check the illustrated detour.
        outside = {c: (1, 2) for c in problem.ordinary}
        detour = [('010', 1), ('001', 1), ('001', 3), ('010', 4)]
        boards = [problem.build((tuple(map(int, b)), y), outside) for b, y in detour]
        assert all(board in membership for board in boards)
        assert all(len(a ^ b) == 6 for a, b in zip(boards, boards[1:]))
        assert sorted({y for part in parts for b, y in part if b == '010'}) == [1, 4, 6]
    return total, len(parts), steps


def check_examples():
    """Check the boards embedded in the offline illustration."""
    text = Path(__file__).with_name('flip_examples.html').read_text(encoding='utf-8')
    rows, _ = JSONDecoder().raw_decode(text.split('const boards = ', 1)[1])
    assert len(rows) == 6
    for w, marks, group, losses in ((6, (1, 2, 3), rows[:4], 3), (8, (1, 4, 5), rows[4:], 4)):
        p = Problem(w, -1, marks)
        boards = []
        for row in group:
            edges = frozenset(divmod(a, w) + divmod(b, w) for a, b in row['pairs'])
            state, _ = p.extract(edges)
            assert state == (tuple(map(int, row['route'])), row['y'])
            boards.append(edges)
        assert all(len(a-b) == losses for a, b in zip(boards, boards[1:]))
        assert (p.path(boards[0], boards[-1]) is not None) == (w == 6)


def check_boards():
    cases = boards = groups = steps = 0
    tests = [(w, d, t) for w in (2, 4, 6, 8) for d in range(1-w, w, 2)
             for t in patterns(w-abs(d))]
    tests.append((10, -1, (1, 4, 7)))
    for w, d, t in tests:
        count, parts, moves = check_board(w, d, t)
        cases += 1
        boards += count
        groups += parts
        steps += moves
    print(f"Full grids through side 8 and one 10x10 case: {cases:,} prescriptions, "
          f"{boards:,} matching instances, {groups:,} components, {steps:,} path steps.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    check_examples()
    check_boards()
    check_strips(6 if args.extended else 5)
