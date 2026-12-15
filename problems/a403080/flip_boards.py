"""Lift the one-line reachability rule and paths to full perfect matchings.

Coordinates are zero-based (row, column). An edge is (row, col, row2, col2).
Offsets are column minus row. Positions on each diagonal start at one.
"""

from reachability import Strip


def _point(d, t):
    return t-1+max(0, -d), t-1+max(0, d)


def _to_origin(pair):
    """Ordinary block path to slots (1, 2), as in ATTACHMENTS.md."""
    left, right = pair
    a, b = sorted(pair)
    path = [pair]
    while (a, b) != (1, 2):
        if a > 1:
            a -= 2
        else:
            b -= 2
        path.append((a, b) if left < right else (b, a))
    if left > right:
        path.append((1, 2))
    return path


class Problem:
    """Side w, prescribed odd line D_d and its ordered marked positions."""

    def __init__(self, w, d, marks):
        if not (isinstance(w, int) and w >= 2 and w % 2 == 0
                and isinstance(d, int) and abs(d) < w and d % 2):
            raise ValueError("Need an even side and an odd offset inside the board")
        self.w, self.d, self.marks = w, d, tuple(marks)
        # Each successive pair of odd lines shares one active even line.
        self.e = 2-w + 4*((d+w-1)//4)
        self.f = 2*d-self.e
        self.far = 2*self.e-d
        self.ordinary = tuple(c for c in range(2-w, w, 4) if c != self.e)
        self.delta = int(abs(self.e) > abs(d))
        self.strip = Strip(w-abs(self.e), self.delta, self.marks)

    def extract(self, board):
        """Validate a matching in either edge orientation, returning state and slots.

        The slots at an ordinary even offset c are in order of the source
        lines c-1, c+1, not in ascending order of the target positions.
        """
        seen = set()
        directions, slots = {}, {}
        for i, j, a, b in board:
            if not all(isinstance(x, int) and 0 <= x < self.w for x in (i, j, a, b)):
                raise ValueError("Vertex outside the board")
            if (a, b) < (i, j):
                i, j, a, b = a, b, i, j
            if (a-i, b-j) not in ((0, 1), (1, 0), (1, 1)):
                raise ValueError("Invalid matching edge")
            if (i, j) in seen or (a, b) in seen:
                raise ValueError("A vertex occurs more than once")
            seen.update(((i, j), (a, b)))
            if i != a and j != b:
                continue
            if (j-i) % 2 == 0:
                i, j, a, b = a, b, i, j
            d = j-i
            if d == self.d:
                directions[min(i, j)+1] = int(b-a == self.e)
            else:
                if d in slots:
                    raise ValueError("Multiple marks on another odd line")
                slots[d] = (b-a, min(a, b)+1)
        if len(seen) != self.w**2:
            raise ValueError("Matching is incomplete")
        if tuple(sorted(directions)) != self.marks:
            raise ValueError("Wrong prescribed marks")

        def slot(d, c):
            if d not in slots or slots[d][0] != c:
                raise ValueError("Missing or misdirected singleton")
            return slots[d][1]

        state = tuple(directions[t] for t in self.marks), slot(self.far, self.e)
        outside = {c: (slot(c-1, c), slot(c+1, c)) for c in self.ordinary}
        return state, outside

    def build(self, state, outside):
        """Construct the unique matching with these local data and ordinary slots."""
        self.strip.label(state)  # checks legal directions and attachment
        route, y = state
        if outside.keys() != set(self.ordinary):
            raise ValueError("Wrong set of ordinary blocks")
        free = {(i, j) for i in range(self.w) for j in range(self.w)}
        edges = []

        def join(p, q):
            if p not in free or q not in free:
                raise ValueError("Edge endpoints are unavailable")
            free.remove(p)
            free.remove(q)
            edges.append(p+q if p < q else q+p)

        def singleton(d, c, u):
            # The far mark is at the unique odd neighbor of u on D_d.
            t = u if u % 2 else u + (1 if abs(d) < abs(c) else -1)
            join(_point(d, t), _point(c, u))

        for c, pair in outside.items():
            left, right = pair
            a, b = sorted(pair)
            if not (isinstance(a, int) and isinstance(b, int)
                    and 1 <= a < b <= self.w-abs(c) and a % 2 and not b % 2):
                raise ValueError("Invalid ordinary slots")
            singleton(c-1, c, left)
            singleton(c+1, c, right)
        singleton(self.far, self.e, y)

        # Each source has two consecutive candidates. Choose the one with
        # the parity of its rank after inserting y on the active side.
        counts = [0, 0]
        for t, bit in zip(self.marks, route, strict=True):
            counts[bit] += 1
            start = t - (self.delta if bit else 1-self.delta)
            rank = counts[bit] + (bit and start >= y)
            u = start + (rank-start) % 2
            join(_point(self.d, t), _point(self.e if bit else self.f, u))

        # Every remaining run pairs uniquely from its first position.
        for i in range(self.w):
            for j in range(self.w):
                if (i, j) in free:
                    join((i, j), (i+1, j+1))
        return frozenset(edges)

    def label(self, board):
        """Return the component label within this problem."""
        state, _ = self.extract(board)
        return self.strip.label(state)

    def path(self, board1, board2):
        """Return None or an iterator of complete boards including both endpoints."""
        x, before = self.extract(board1)
        z, after = self.extract(board2)
        local = self.strip.path(x, z)
        if local is None:
            return None

        def walk():
            for state in local:
                yield self.build(state, before)
            for c in self.ordinary:
                if before[c] == after[c]:
                    continue
                first = _to_origin(before[c])
                second = _to_origin(after[c])
                for pair in first[1:] + second[-2::-1]:
                    before[c] = pair
                    yield self.build(z, before)

        return walk()
