"""All move budgets on small trees of polygons, including triangles.

Test the strongest per-move statement directly on matching differences.
For all two states and each ordering of their changed face bits, no step
in the resulting path costs more than the original simultaneous change.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

from check_fused import arrows, matchings, patch
from fused import component_counts


def check(spec, leaves):
    faces, edges, loops = patch(spec)
    last = 1 + max(max(e) for e in edges)
    tails = [(u, last+j) for j, u in enumerate(leaves)]
    edges.extend(tails)
    states, bits = matchings(edges)
    ref = arrows(states[0], edges, bits)
    assert len(states) == 2**len(faces)
    labels = {0: 0}
    for i, loop in enumerate(loops):
        mask = sum(1 << e for e in loop)
        labels.update({a ^ mask: x | (1 << i) for a, x in labels.items()})
    lookup = {}
    for state in states:
        heads = arrows(state, edges, bits)
        changed = sum(1 << i for i, (h, k) in enumerate(zip(ref, heads)) if h != k)
        lookup[labels[changed]] = state
    assert len(lookup) == len(states)
    costs = defaultdict(list)
    pairs = multi = 0
    for x, y in combinations(lookup, 2):
        amount = (lookup[x] ^ lookup[y]).bit_count()
        costs[amount].append((x, y))
        pairs += 1
        delta = x ^ y
        if delta.bit_count() < 2:
            continue
        multi += 1
        # Check every edge of the subcube between x and y. These are
        # exactly the steps occurring in some order of the reversals.
        part = delta
        while part:
            v = x ^ part
            for i in range(len(faces)):
                if part & (1 << i):
                    w = v ^ (1 << i)
                    assert (lookup[v] ^ lookup[w]).bit_count() <= amount, (spec, x, y)
            part = (part-1) & delta

    # Incrementally join all pairs of matchings within the current budget.
    labels = {x: x for x in lookup}
    budgets = 0
    for budget in range(0, len(edges)+1, 2):
        for x, y in costs[budget]:
            a, b = labels[x], labels[y]
            if a != b:
                for k in labels:
                    if labels[k] == a:
                        labels[k] = b
        observed = Counter(Counter(labels.values()).values())
        assert component_counts(faces, tails, budget) == observed, (spec, leaves, budget)
        budgets += 1
    return Counter(patches=1, pairs=pairs, multiple=multi, budgets=budgets)


def cases():
    # A chain can contain triangles only at its ends.
    for n in range(1, 5):
        for sizes in product(range(3, 7), repeat=n):
            if 3 in sizes[1:-1]:
                continue
            yield (sizes[0],) + tuple((i, 2 if i else 0, k) for i, k in enumerate(sizes[1:]))
    for widths in product(range(3, 7), repeat=3):
        yield (6,) + tuple((0, 2*i, k) for i, k in enumerate(widths))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    totals = Counter()
    for spec in cases():
        _, edges, _ = patch(spec)
        degree = Counter(u for e in edges for u in e)
        available = sorted(u for u in degree if degree[u] == 2)
        assert max(degree.values()) <= 3
        # Test a sparse and a dense attachment with even total edge count.
        for leaves in (available[:len(edges) % 2],
                       available[:len(available) - (len(edges)+len(available)) % 2]):
            totals.update(check(spec, leaves))
    print("All budget tests:", dict(totals))
