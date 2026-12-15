"""Compare the two counting recurrences on finite examples.

The physical-position scan follows ComponentTransfer.lean and
ComponentResults.lean. It reads no run lengths, gap data or route labels.
The comparison checks the implementations, without proving equivalence.
"""
from random import Random

from component_count import component_count
from reachability import Strip


def transfer_count(size, delta, marks):
    """Count normal words at the first legal attachment of each piece."""
    width = size - 1 + 2*delta
    marked = set(marks)
    total = 0
    for y in range(1, size+1):
        # Watch asks for odd z+s[z+delta-1] at y, even at its two predecessors.
        required = {z+delta-1: (int(z == y)-z) % 2 for z in range(max(1, y-2), y+1)}
        counts = {(0, 0): 1}
        for t in range(width):
            # u, v, w are prefix parities at t-1, t and t+1.
            following = {}
            internal = t in marked and t+1 in marked
            two = internal and t-1 not in marked and t+2 not in marked
            blocked_side = y <= t-delta if t % 2 else y >= t-delta+2
            for (u, v), count in counts.items():
                if t in required and required[t] != v:
                    continue
                for w in ((0, 1) if t+1 in marked else (v,)):
                    if internal and v != (t-delta) % 2:
                        if not (two and blocked_side and u == 1-delta and w == delta):
                            continue
                    following[v, w] = following.get((v, w), 0) + count
            counts = following
            if not counts:
                break
        # The last prefix is 1. Watch can still constrain it at the right end.
        if required.get(width, 1) == 1:
            total += sum(n for (_, v), n in counts.items() if v == 1)
    return total


def patterns(width, t=1):
    """All tilings of the line by a mark or a consecutive unmarked pair."""
    if t > width:
        yield ()
        return
    for rest in patterns(width, t+1):
        yield (t,) + rest
    if t < width:
        yield from patterns(width, t+2)


def random_pattern(rng, width, first, last):
    # Reserve one mark or one unmarked pair at each end, then tile the middle.
    marks = [1] if first else []
    t = 2 if first else 3
    stop = width if last else width-1
    while t < stop:
        if t+1 == stop or rng.randrange(2):
            marks.append(t)
            t += 1
        else:
            t += 2
    if last:
        marks.append(width)
    return tuple(marks)


def check(width, delta, marks):
    size = width+1-2*delta
    actual = transfer_count(size, delta, marks)
    expected = component_count(Strip(size, delta, marks))
    assert actual == expected, (width, delta, marks, actual, expected)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    small = extra = longer = 0
    for size in range(2, 13, 2):
        for delta in (0, 1):
            width = size-1+2*delta
            for marks in patterns(width):
                check(width, delta, marks)
                if width <= 11:
                    small += 1
                else:
                    extra += 1
    rng = Random(403080)
    for width in (15, 31, 63, 127):
        for first in (False, True):
            for last in (False, True):
                for _ in range(8):
                    marks = random_pattern(rng, width, first, last)
                    for delta in (0, 1):
                        check(width, delta, marks)
                        longer += 1
    # Seventy-six pairs of adjacent marks followed by one isolated mark.
    for delta in (0, 1):
        check(305, delta, tuple(t for t in range(1, 306) if t % 4 in (1, 2)))
    assert (small, extra, longer) == (463, 377, 256)
    print(f'Both counting recurrences agree on {small} strips through width 11, '
          f'{extra} more with width 13, {longer} seeded cases and 2 width-305 cases.')
