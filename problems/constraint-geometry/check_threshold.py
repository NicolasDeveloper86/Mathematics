"""Find the least universal move length for permutation step words.

The calculation of M uses product sets and first/last letters. The separate
test enumerates actual words and connects them by arbitrary equal-product
rewrites of contiguous blocks. See PRODUCT.md for the proof for all lengths.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

from check_products import multiply


def powers(steps):
    """Compute as far as one length after the saturation bound."""
    levels = [{tuple(range(len(steps[0])))}]
    while True:
        levels.append({multiply(y, x) for y in levels[-1] for x in steps})
        if len(levels[-1]) == len(levels[-2]):
            levels.append({multiply(y, x) for y in levels[-1] for x in steps})
            return levels


def separated(steps, middle):
    """Products whose feasible first-letter graph is disconnected."""
    graphs = defaultdict(lambda: defaultdict(set))
    for z in steps:
        initial = defaultdict(set)
        for y in middle:
            yz = multiply(y, z)
            for x in steps:
                initial[multiply(x, yz)].add(x)
        for value, letters in initial.items():
            for x in letters:
                graphs[value][x].update(letters)
    bad = set()
    for value, graph in graphs.items():
        start = next(iter(graph))
        seen, todo = {start}, [start]
        while todo:
            new = graph[todo.pop()] - seen
            todo.extend(new)
            seen.update(new)
        if seen != graph.keys():
            bad.add(value)
    return bad


def threshold(steps):
    """Exact M, using the small graphs through length t+1."""
    levels = powers(steps)
    return max((k for k in range(2, len(levels)-1)
                if separated(steps, levels[k-2])), default=1)


def literal_connected(words, length, cap):
    # If all coordinates outside a window agree, cancellation of the
    # common prefix/suffix forces the two inner products to be equal.
    # A shorter window can always be enlarged up to min(length, cap).
    width = min(cap, length)
    edges = defaultdict(set)
    for i in range(length-width+1):
        rep = {}
        for w in words:
            key = w[:i], w[i+width:]
            other = rep.setdefault(key, w)
            edges[w].add(other)
            edges[other].add(w)
    seen, todo = {words[0]}, [words[0]]
    while todo:
        new = edges[todo.pop()] - seen
        todo.extend(new)
        seen.update(new)
    return len(seen) == len(words)


def open_interval_connected(steps, levels, length, value):
    """Test connectivity of the whole open interval in the layered diagram."""
    vertices = {(i, g) for i in range(1, length) for g in levels[i]
                if any(multiply(g, h) == value for h in levels[length-i])}
    graph = defaultdict(set)
    for i, g in vertices:
        for x in steps:
            v = i+1, multiply(g, x)
            if v in vertices:
                graph[i, g].add(v)
                graph[v].add((i, g))
    start = next(iter(vertices))
    seen, todo = {start}, [start]
    while todo:
        new = graph[todo.pop()] - seen
        todo.extend(new)
        seen.update(new)
    return seen == vertices


def check(steps, intervals=None):
    levels = powers(steps)
    m = threshold(steps)
    necessary = m == 1
    cases = 0
    for length in range(2, len(levels)):
        buckets = defaultdict(list)
        for w in product(steps, repeat=length):
            total = tuple(range(len(steps[0])))
            for s in w:
                total = multiply(total, s)
            buckets[total].append(w)
        assert buckets.keys() == levels[length]
        bad = separated(steps, levels[length-2])
        for value, words in buckets.items():
            connected = open_interval_connected(steps, levels, length, value)
            assert connected == (value not in bad)
            if intervals is not None:
                intervals["connected" if connected else "disconnected"] += 1
            assert literal_connected(words, length, length-1) == (value not in bad)
            assert literal_connected(words, length, m)
            if m > 1 and not literal_connected(words, length, m-1):
                necessary = True
            cases += 1
    assert necessary
    return m, cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    group = tuple(permutations(range(3)))
    distribution = Counter()
    intervals = Counter()
    total = 0
    for size in range(1, len(group)+1):
        for alphabet in combinations(group, size):
            m, cases = check(alphabet, intervals)
            distribution[m] += 1
            total += cases
    print("All 63 nonempty subsets of S3, product/length cases:", total)
    print("Counts by least universal length:", dict(distribution))
    print("Ranked open intervals:", dict(intervals))
