"""Compare three-bit switch rules, partitions, and principal trapspaces.

No Lean or check_switches.js routines are used. Every site's gate is a truth
table on its two possible inputs. All 16**3 networks are considered.
"""
from collections import Counter, defaultdict
from itertools import product


V = range(3)
STATES = frozenset(product((0, 1), repeat=3))
BITS = tuple(product((0, 1), repeat=2))
GATES = tuple(dict(zip(BITS, table)) for table in product((0, 1), repeat=4))


def toggle(x, i):
    return x[:i] + (1 - x[i],) + x[i+1:]


def gate(table, x, i):
    return table[i][x[:i] + x[i+1:]]


def network_type(table):
    # For each neighbor use, collect the input values that can never disable it.
    uses = {i: {} for i in V}
    for i in V:
        for j in V:
            if i == j:
                continue
            bad = {1-x[j] for x in STATES if gate(table, x, i) and not gate(table, toggle(x, j), i)}
            if bad:
                uses[j][i] = {0, 1} - bad
    unate = all(good for row in uses.values() for good in row.values())
    common = all(set.intersection({0, 1}, *row.values()) for row in uses.values())
    path = 2 not in uses[0] and 0 not in uses[2]
    # Eliminate sinks to check acyclicity of the directed input graph.
    live = set(V)
    while live:
        sinks = {j for j in live if not live.intersection(uses[j])}
        if not sinks:
            break
        live -= sinks
    return unate, common, path, not live


def component(table, start):
    seen, todo = {start}, [start]
    while todo:
        x = todo.pop()
        for i in V:
            y = toggle(x, i)
            if gate(table, x, i) and y not in seen:
                seen.add(y)
                todo.append(y)
    return frozenset(seen)


def trapspace(table, start):
    # Synchronous f, then coordinate hull, as in Gadouleau, p. 6.
    box = {start}
    for _ in V:
        outputs = {tuple(x[i] ^ gate(table, x, i) for i in V) for x in box}
        box = set(product(*map(set, zip(*(box | outputs)))))
    return frozenset(box)


def marking(table, start):
    # Sequentially accumulate available symbols, as in delete relaxation.
    available = [{value} for value in start]
    while True:
        for i in V:
            if len(available[i]) == 1 and any(
                    gate(table, x, i) for x in product(*available)):
                available[i] = {0, 1}
                break
        else:
            return frozenset(product(*available))


def is_box(part):
    return len(part) == 2**sum(len(set(c)) == 2 for c in zip(*part))


def main():
    example = frozenset(frozenset(tuple(map(int, s)) for s in block.split())
                        for block in ("000 100", "010 011", "001 101 111 110"))
    totals, partitions = Counter(), defaultdict(set)
    for table in product(GATES, repeat=3):
        unate, common, path, dag = network_type(table)
        boxes = {x: trapspace(table, x) for x in STATES}
        assert all(boxes[x] == marking(table, x) for x in STATES)
        actual = frozenset(component(table, x) for x in STATES)
        predicted = frozenset(frozenset(y for y in STATES if boxes[x] == boxes[y])
                              for x in STATES)
        if common or dag or (path and unate):
            assert actual == predicted
        if dag:
            assert all(is_box(c) for c in actual)
        for label, applies in (("all", True), ("global", common), ("acyclic", dag),
                               ("path", path and unate)):
            if applies:
                totals[label] += 1
                partitions[label].add(actual)
        if path and unate and all(
                (gate(table, x, 0), gate(table, x, 1), gate(table, x, 2))
                == (1-x[1], x[0]*x[2], x[1]) for x in STATES):
            assert actual == example and not common and not dag
            totals["witness"] += 1
    assert totals["witness"] == 1
    earlier = partitions["acyclic"] | partitions["global"]
    extra = partitions["path"] - earlier
    assert example in extra
    relabelings = {
        frozenset(frozenset(tuple(a ^ b for a, b in zip(x, mask)) for x in block)
                  for block in example)
        for mask in STATES
    }
    assert extra == relabelings
    for name in ("all", "global", "acyclic", "path"):
        print(name, totals[name], "gate assignments,", len(partitions[name]), "partitions")
    print("Unate A-B-C partitions outside both comparison classes:", len(extra))
    print("All of these arise by independently relabeling the three witness bits.")
    print("Three-bit principal trapspace = marking box in every case.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
