"""Compare the component size formula with actual short-flip components.

Run python -B problems/a403080/verify_component_size.py from the project root.
"""
from collections import Counter

from component_size import component_size, local_size
from flip_boards import Problem
from reachability import Strip
from verify_reachability import components, local_masks, patterns
from verify_short_flips import analyze


def check_boards():
    tests = [(w, d, marks) for w in (2, 4, 6, 8) for d in range(1-w, w, 2)
             for marks in patterns(w-abs(d))]
    tests.append((10, -1, (1, 4, 7)))
    boards = groups = 0
    for w, d, marks in tests:
        problem = Problem(w, d, marks)
        actual, predicted = Counter(), {}

        def visit(index, state, edges):
            actual[index] += 1
            size = component_size(problem, edges)
            assert predicted.setdefault(index, size) == size, (w, d, marks, state)

        n, parts = analyze(w, marks, d, visit)
        assert n == actual.total() and len(parts) == len(actual)
        assert predicted == dict(actual), (w, d, marks, predicted, actual)
        boards += n
        groups += len(parts)
    assert (len(tests), boards, groups) == (101, 92164, 153)
    print(f'Whole boards: {len(tests)} prescriptions, {boards:,} instances, {groups} groups.')


def check_local():
    cases = states = groups = 0
    for r in range(1, 7):
        for longer, sign in ((True, -1), (True, 1), (False, -1)):
            size = 2*r if longer else 2*r-2
            if not size:
                continue
            for marks in patterns(2*r-1):
                strip = Strip(size, int(not longer), marks)
                masks = local_masks(r, longer, marks, sign)
                cases += 1
                for part in components(masks):
                    groups += 1
                    for state in part:
                        states += 1
                        assert local_size(strip, state) == len(part), (r, longer, sign, marks, state)
    assert (cases, states, groups) == (695, 153742, 1966)
    print(f'Local strips: {cases} cases, {states:,} states, {groups:,} groups.')


def check_examples():
    # The ordinary blocks have 2, 12, 30, 12 and 2 assignments. Compute
    # each group on the affected lines by comparing actual edge masks.
    for middle, expected in ((4, [1, 3, 5, 5, 6]), (6, [2, 2, 5, 5, 6])):
        p = Problem(12, -1, (1, middle, 11))
        outside = {d: (1, 2) for d in p.ordinary}
        parts = list(components(local_masks(6, False, p.marks, -1)))
        assert sorted(map(len, parts)) == expected
        for part in parts:
            for state in part:
                board = p.build(state, outside)
                assert component_size(p, board) == 17280 * len(part)
        assert sum(component_size(p, p.build(part[0], outside)) for part in parts) == 345600

    # A single very large gap rules out scanning all attachment positions.
    sparse = Strip(10**18, 1, (3,))
    assert local_size(sparse, ((1,), 1)) == 1
    assert local_size(sparse, ((1,), 4)) == 10**18 // 2 - 1
    # Every attachment is internal to this run. One of 500 bits is pinned.
    full = Strip(500, 1, range(1, 502))
    assert local_size(full, ((0,) + (1,)*499 + (0,), 1)) == 500 * 2**499


def check_rejections():
    p = Problem(8, -1, (1, 4, 5))
    board = p.build(((0, 0, 1), 6), {d: (1, 2) for d in p.ordinary})
    reversed_edges = [edge[2:]+edge[:2] for edge in board]
    assert component_size(p, reversed_edges) == 48
    for function, x, arg in (
        (local_size, p.strip, ((1,), 1)),             # missing bits
        (local_size, p.strip, ((0, 0, 0), 1)),       # even route
        (local_size, p.strip, ((0, 0, 1), 5)),       # illegal attachment
        (local_size, p.strip, ((0, 0, 1), 7)),       # outside the line
        (component_size, p, reversed_edges[1:]),       # incomplete board
        (component_size, Problem(8, -1, (3, 4, 5)), board),  # different prescription
    ):
        try:
            function(x, arg)
        except ValueError:
            continue
        raise AssertionError(f'Accepted invalid input {arg}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    check_rejections()
    check_examples()
    check_boards()
    check_local()
