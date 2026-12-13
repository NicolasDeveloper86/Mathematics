"""Exact evaluation of the formulas in TWO_LINES and FOUR_FEWER.

Use one-based mark positions on D_d (column minus row = d). Python 3.10+.
"""
from collections import defaultdict
from fractions import Fraction
from math import factorial


def maximum(n):
    return factorial(n - n % 2) * factorial(n + n % 2)


def exact(value):
    """Do not let floor division conceal a wrong counting formula."""
    if value.denominator != 1 or value < 0:
        raise ArithmeticError(value)
    return int(value)


def third(n):
    """T(n,n(n-1)-2) counts boards with four fewer diagonal edges."""
    if n < 2:
        raise ValueError("the third entry requires n >= 2")
    s = Fraction(2*n*(n-1)*(2*n+5), 9)
    same = Fraction(2*n*(n-1)*(12*n**3 + 42*n**2 + 112*n + 187), 675)
    flank = Fraction((n-1)*(n-2)*(n+3), 18)
    if n % 2:
        center = Fraction((n-1)*(n+2)*(4*n-23), 180)
    else:
        center = Fraction((n+1)*(4*n**3 - 5*n**2 + 5*n - 2), 12*(n-1))
    return exact(maximum(n) * (s*s/2 - same - flank + center))


def path_factor(short, long):
    """Weighted matching polynomial of the common runs, off the center."""
    shifted = {t-1: j for j, t in enumerate(long)}
    prior = None
    before, current = Fraction(1), Fraction(1)
    for u in short:
        j = shifted.get(u)
        if prior is not None and j == prior + 1:
            before, current = current, current - before/16
        else:
            before = current
        prior = j
    return current


def _free(state):
    """Record one free index. A negative initial parity means none seen yet."""
    initial, run = state
    if initial == -1:
        return (run, 0), 1
    return (initial, 0), (0 if run else 2)


def _end(n, state):
    initial, run = state
    if initial == -1:
        return n % 2
    if n % 2:
        return 1
    return (-1)**run * Fraction(2*n - 2 + initial + run, 2)


def center_count(n, a, b):
    """Merge increasing lists, summing signed subsets by initial and final parity."""
    empty = (-1, 0)
    states = {(empty, empty): 1}
    i = j = 0
    while i < len(a) or j < len(b):
        u = min(a[i] if i < len(a) else 2*n, b[j] if j < len(b) else 2*n)
        in_a = i < len(a) and a[i] == u
        in_b = j < len(b) and b[j] == u
        nxt = defaultdict(int)
        for (x, y), v in states.items():
            if in_a and in_b:
                x1, y1 = (x[0], 1-x[1]), (y[0], 1-y[1])
                nxt[x1, y1] += v * (-1)**(u+1)
            x0, mx = _free(x) if in_a else (x, 1)
            y0, my = _free(y) if in_b else (y, 1)
            if mx and my:
                nxt[x0, y0] += v * mx * my
        states = nxt
        i += in_a
        j += in_b
    total = sum(v * _end(n, x) * _end(n, y) for (x, y), v in states.items())
    divisor = n*(n+1) if n % 2 else (n*(n-1))**2
    return exact(total * Fraction(maximum(n), divisor))


def two_lines(n, d, a, e, b):
    """Prescribe a on D_d and b on D_e. All other odd lines have one mark."""
    if n < 1 or d == e:
        raise ValueError("need positive n and two distinct lines")
    for offset, marks in ((d, a), (e, b)):
        length = 2*n - abs(offset)
        if length <= 0 or length % 2 == 0 or len(marks) % 2 != 1:
            raise ValueError("need an odd line with an odd number of marks")
        prev = 0
        for t in marks:
            if not (prev < t <= length and (t-prev) % 2 == 1):
                raise ValueError("positions must be increasing with even gaps")
            prev = t
    if abs(d-e) == 2 and d == -e:
        return center_count(n, a, b)
    r, s = (2*n-abs(d)+1)//2, (2*n-abs(e)+1)//2
    base = Fraction(maximum(n)*4**((len(a)+len(b)-2)//2), r*s)
    if abs(d-e) == 2:
        base *= path_factor(a, b) if r < s else path_factor(b, a)
    return exact(base)
