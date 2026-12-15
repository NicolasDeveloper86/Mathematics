"""Count the components of a one-line prescription. See COMPONENT_COUNT.md."""
from itertools import groupby

from reachability import Strip


def component_count(strip: Strip) -> int:
    """Count groups using four counters and one pass over the prescribed marks."""
    marks, delta = strip.marks, strip.delta
    skip_first = marks[0] - delta == 0
    skip_last = marks[-1] - delta == strip.size
    if skip_first and skip_last and len(marks) == marks[-1] - marks[0] + 1:
        # The one fully marked run has only internal attachment positions.
        return 1

    # left[p] counts choices for the runs processed so far, assuming a gap
    # to their right. counted[p] has already chosen the first feasible gap.
    left = [1, 0]
    counted = [int(not skip_first), 0]
    start = 1
    for _, run in groupby(enumerate(marks, 1), lambda item: item[1] - item[0]):
        length = sum(1 for _ in run)
        last = start + length - 1 == len(marks)
        next_left, next_counted = [0, 0], [0, 0]
        for p in (0, 1):
            for r in (0, 1):
                double = length == 2 and p == 1 - delta and r == delta
                left_choices = 2 if double and start % 2 == 0 else 1
                right_choices = 2 if double and start % 2 == 1 else 1
                barrier = length == 1 and p != r and p == (start - delta) % 2

                next_left[r] += left[p] * left_choices
                next_counted[r] += counted[p] * right_choices
                if not (last and skip_last):
                    # Subtract choices shared with the previous available gap.
                    first = start == 1 and skip_first
                    common = 0 if first or barrier else 1
                    next_counted[r] += left[p] * (left_choices - common)
        left, counted = next_left, next_counted
        start += length
    return counted[1]
