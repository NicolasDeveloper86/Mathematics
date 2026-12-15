"""Count one component from a matching or an affected-strip state."""

from flip_boards import Problem
from reachability import Strip


def local_size(strip: Strip, state) -> int:
    """Count states reachable from (route, attachment) in O(m) arithmetic steps.

    There are m prescribed marks. The interval scan depends on m even when
    the physical line is very long. The input is checked by Strip._prefix.
    """
    _, y = state
    c = strip._normal(strip._prefix(state), y)
    a, m, size = strip.a, strip.m, strip.size

    # Restrict to the piece of the standard route containing y. Two
    # consecutive unavailable positions can only begin at a prefix change.
    left, right = 1, size
    for i in range(1, m+1):
        q = a[i]
        if 1 <= q < size and c[i-1] != c[i] and (q+c[i-1]) % 2 == 0:
            if q+1 < y:
                left = q+2
            else:
                right = q-1
                break

    # In interval j exactly j starts precede the attachment. A blocked
    # two-mark run fixes one internal entry on the indicated side only.
    free = len(strip.internal)
    change = [0] * (m+1)
    for i in strip.internal:
        if (i-1 in strip.internal or i+1 in strip.internal
                or c[i-1] != 1-strip.delta or c[i+1] != strip.delta):
            continue
        if i % 2:
            free -= 1
            change[i] += 1      # release as soon as the attachment passes a[i]
        else:
            change[i+1] -= 1    # fix it after passing a[i+1] = a[i]+1

    total = 0
    for j in range(m+1):
        free += change[j]
        lo = max(left, a[j]+1 if j else 1)
        hi = min(right, a[j+1] if j < m else size)
        if lo > hi:
            continue
        # Legal attachments have z+c[j] odd. An interval internal to
        # a run has just one position. If legal, it pins entry j.
        legal = (hi-lo+1+(lo+c[j]) % 2) // 2
        total += legal * (1 << (free - int(j in strip.internal)))
    return total


def component_size(problem: Problem, board) -> int:
    """Validate a full matching and return the size of its reachable set."""
    state, _ = problem.extract(board)
    result = local_size(problem.strip, state)
    for d in problem.ordinary:
        s = (problem.w-abs(d)) // 2
        result *= s * (s+1)
    return result
