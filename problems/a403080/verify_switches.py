"""Check the switch bijection against every matching on the 4x4 and 6x6 boards.

Run python -B problems/a403080/verify_switches.py. No dependencies.
"""
from collections import Counter, defaultdict
from itertools import product


def boards(w, free):
    if not free:
        yield ()
        return
    p = (free & -free).bit_length()-1
    i, j = divmod(p, w)
    for a, b in ((i, j+1), (i+1, j), (i+1, j+1)):
        if a < w and b < w and (free >> (a*w+b)) & 1:
            for tail in boards(w, free ^ (1 << p) ^ (1 << (a*w+b))):
                yield ((i, j, a, b),) + tail


def mate(y, first):
    return first + ((y-first) ^ 1)


def encode(t, delta, route, y):
    left, right = t[0]-delta, t[-1]-delta
    if left < y <= right:
        y0 = y if y % 2 == 0 else mate(y, left+1)
        bit = int(y != y0)
    else:
        y0, bit = y, (route[0] if y <= left else route[-1])
    return y0, route[1:-1] + (bit,)


def decode(t, delta, y0, bits):
    left, right = t[0]-delta, t[-1]-delta
    middle, bit = bits[:-1], bits[-1]
    if left < y0 <= right:
        y = mate(y0, left+1) if bit else y0
        before = sum(v for x, v in zip(t[1:-1], middle) if x-delta < y)
        a = (1-y-before) % 2
    elif y0 <= left:
        y, a = y0, bit
    else:
        y, a = y0, (1-bit-sum(middle)) % 2
    b = (1-a-sum(middle)) % 2
    return (a,) + middle + (b,), y


def check(w):
    singles = defaultdict(set)
    classes = defaultdict(dict)
    routes = Counter()
    seen = 0
    for edges in boards(w, (1 << (w*w))-1):
        seen += 1
        marks = defaultdict(list)
        for i, j, a, b in edges:
            if i != a and j != b:
                continue
            if (j-i) % 2 == 0:
                i, j, a, b = a, b, i, j
            marks[j-i].append((min(i, j)+1, b-a, min(a, b)+1))
        exceptional = [d for d in marks if len(marks[d]) > 1]
        if len(exceptional) > 1:
            continue
        for d in exceptional or list(marks):
            if abs(d) == w-1:
                continue
            # Odd cut determined directly by the number of earlier vertices.
            prefix = sum(w-abs(k) for k in range(1-w, d))
            e = d-1 if prefix % 2 else d+1
            far = 2*e-d
            delta = int(abs(e) > abs(d))
            t, targets, _ = zip(*sorted(marks[d]))
            route = tuple(int(v == e) for v in targets)
            (_, at, y), = marks[far]
            assert at == e and sum(route) % 2 == 1
            outside = tuple(sorted((k, *v[0]) for k, v in marks.items() if k not in (d, far)))
            if not exceptional:
                key = (outside, y)
                assert key not in singles[d, t[0]]
                singles[d, t[0]].add(key)
                continue
            y0, bits = encode(t, delta, route, y)
            assert decode(t, delta, y0, bits) == (route, y)
            for i in range(1, len(t)-1):
                flip = list(bits)
                flip[i-1] ^= 1
                new_route, new_y = decode(t, delta, y0, tuple(flip))
                changed = {k for k in range(len(t)) if route[k] != new_route[k]}
                assert new_y == y and changed == {i, 0 if t[i]-delta < y else len(t)-1}
            group = classes[d, t, outside, y0]
            assert bits not in group
            group[bits] = edges
            if w == 6 and d == -1 and t == (1, 2, 3):
                routes[tuple(p for p, use in zip(t, route) if use)] += 1

    # Check every possible baseline matching and bit word, including any missing class.
    for d in range(1-w, w, 2):
        length = w-abs(d)
        for pattern in product((0, 1), repeat=length):
            t = tuple(i for i, v in enumerate(pattern, 1) if v)
            if len(t) < 3 or len(t) % 2 == 0 or any((i-x) % 2 for i, x in enumerate(t, 1)):
                continue
            assert singles[d, t[0]]
            for outside, y0 in singles[d, t[0]]:
                assert (d, t, outside, y0) in classes
    for (d, t, outside, y0), group in classes.items():
        assert (outside, y0) in singles[d, t[0]]
        assert set(group) == set(product((0, 1), repeat=len(t)-1))
        assert len(set(group.values())) == len(group)
    if w == 6:
        assert routes == {(1,): 16, (2,): 12, (3,): 16, (1, 2, 3): 20}
        print("6x6 fixed triple, routes to the center:", dict(routes))
    print(f"{w}x{w}: {seen:,} boards, {sum(map(len, classes.values())):,} eligible with extra marks, "
          f"{len(classes):,} complete switch families.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O, so checks are enabled.")
    for w in (4, 6):
        check(w)
