"""Short-flip connectivity for a single prescribed odd line. See REACHABILITY.md.

Strip(size, delta, marks) works directly with states (direction_tuple, y).
Directions and prefix parities use 1 for the active side. Positions start at 1.
The graph is never built by the decision algorithm.
"""
from bisect import bisect_left
from itertools import accumulate
from operator import xor


def directions(prefix):
    return tuple(x ^ y for x, y in zip(prefix, prefix[1:]))


class Strip:
    def __init__(self, size, delta, marks):
        """size is the length of E. delta is 1 exactly when E is shorter than X."""
        marks = tuple(marks)
        width = size-1+2*delta
        if (delta not in (0, 1) or size < 2 or size % 2 or len(marks) % 2 == 0
                or any(not 1 <= t <= width or (t-i) % 2 for i, t in enumerate(marks, 1))
                or any(t >= u for t, u in zip(marks, marks[1:]))):
            raise ValueError("Expected a positive even size and an admissible odd pattern.")
        self.size = size
        self.delta = delta
        self.marks = marks
        self.m = len(marks)
        # One-based indexing. s[i] is the parity through mark i.
        self.a = (None,) + tuple(t-delta for t in marks)
        self.internal = {i for i in range(1, self.m) if self.a[i+1] == self.a[i]+1}

    def _k(self, y):
        return bisect_left(self.a, y, lo=1)-1

    def _prefix(self, state):
        b, y = state
        if len(b) != self.m or any(x not in (0, 1) for x in b):
            raise ValueError("One direction bit is required per mark.")
        if not isinstance(y, int) or not 1 <= y <= self.size:
            raise ValueError("Attachment outside the active line.")
        s = list(accumulate(b, xor, initial=0))
        if not s[-1] or (s[self._k(y)]+y) % 2 != 1:
            raise ValueError("Invalid route or attachment parity.")
        return s

    def _blocked(self, s, i, y):
        # Apply only at an internal index with y != a[i]+1.
        return (s[i-1] == 1-self.delta and s[i+1] == self.delta
                and i % 2 == int(y <= self.a[i]))

    def _normal(self, s, y):
        out = s.copy()
        for i in self.internal:
            # Trapped directions occur only inside a maximal run of two.
            if (i-1 not in self.internal and i+1 not in self.internal
                    and y != self.a[i]+1 and self._blocked(s, i, y)):
                continue
            out[i] = self.a[i] % 2
        return out

    def label(self, state):
        """Two valid states of this strip communicate iff these labels agree.

        The second entry is the last forbidden consecutive pair below y,
        identified by its first position (zero when no such pair exists).
        """
        _, y = state
        s = self._normal(self._prefix(state), y)
        last = 0
        for i in range(1, self.m+1):
            q = self.a[i]
            if (1 <= q and q+1 < y and s[i-1] != s[i]
                    and (q+s[i-1]) % 2 == 0):
                last = q
        return directions(s), last

    def _normalize_path(self, state):
        b, y = state
        s = self._prefix(state)
        goal = self._normal(s, y)
        states = [(tuple(b), y)]

        def toggle(i):
            assert i in self.internal and self.a[i]+1 != y and not self._blocked(s, i, y)
            s[i] ^= 1
            states.append((directions(s), y))

        for i in range(1, self.m):
            if s[i] == goal[i]:
                continue
            if self._blocked(s, i, y):
                helper = i-1 if i-1 in self.internal else i+1
                toggle(helper)
                toggle(i)
                toggle(helper)
            else:
                toggle(i)
        assert s == goal
        return states

    def path(self, first, second):
        """A constructive path of local states, or None. Shortest length is not promised."""
        if self.label(first) != self.label(second):
            return None
        if first == second:
            return [(tuple(first[0]), first[1])]
        start = self._normalize_path(first)
        end = self._normalize_path(second)
        b, y = start[-1]
        z = end[-1][1]
        step = 1 if z >= y else -1
        s = self._prefix(start[-1])
        for v in range(y+step, z+step, step):
            if (s[self._k(v)]+v) % 2:
                assert abs(start[-1][1]-v) <= 2
                start.append((b, v))
        assert start[-1] == end[-1]
        return start + end[-2::-1]
