"""Compute short-move group sizes on a tree of polygons, without enumerating pairings.

Faces are sequences of distinct vertex labels in cyclic order, omitting the
closing vertex. Extra edges form attached trees. See FUSED.md for hypotheses.
The input is assumed to be a valid patch of the stated kind.
"""
from collections import defaultdict
from itertools import product

FREE = 2  # other labels are the actual bit values 0 and 1


def reference(edges):
    """An orientation with even indegree. Edges are pairs of distinct labels."""
    incident = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        incident[u].append((v, i))
        incident[v].append((u, i))
    order = [edges[0][0]]
    parent = {order[0]: None}
    for u in order:
        for v, i in incident[u]:
            if v not in parent:
                parent[v] = (u, i)
                order.append(v)
    assert len(order) == len(incident)
    heads = [u for u, v in edges]
    for v in reversed(order):
        if sum(heads[i] == v for w, i in incident[v]) % 2:
            assert parent[v] is not None, "Odd edge count"
            u, i = parent[v]
            heads[i] = u if heads[i] == v else v
    return heads, incident


def gates(faces, extra_edges, budget=6):
    """A face cost is base + 2 for each parent in its unfavorable setting."""
    edges, owners, sides = [], defaultdict(list), []
    position = {}
    for i, face in enumerate(faces):
        loop = set()
        for u, v in zip(face, (*face[1:], face[0])):
            key = frozenset((u, v))
            if key not in position:
                position[key] = len(edges)
                edges.append((u, v))
            j = position[key]
            owners[j].append(i)
            loop.add(j)
        sides.append(loop)
    edges.extend(extra_edges)
    heads, incident = reference(edges)
    rules = []
    for i, face in enumerate(faces):
        base = len(face)
        contributions = defaultdict(list)
        for u in face:
            assert len(incident[u]) <= 3
            for _, j in incident[u]:
                if j in sides[i]:
                    continue
                if owners[j]:
                    neighbor, = owners[j]
                    contributions[neighbor].append(int(heads[j] == u))
                else:
                    base += heads[j] == u
        preferences = {}
        for neighbor, incoming in contributions.items():
            assert len(incoming) == 2
            if sum(incoming) == 1:
                base += 1
            else:
                preferences[neighbor] = incoming[0]  # value giving zero detours
        assert base % 2 == 0
        # Constant gates do not need their input variables.
        if base > budget or base + 2*len(preferences) <= budget:
            preferences.clear()
        rules.append((base, preferences))
    return rules


def evaluate(rules, z, budget=6):
    """Sum z**(number of mobile faces) over all component signatures."""
    n = len(rules)
    # Variable i is linked to its own factor n+i and every factor using i.
    neighbors = [[] for _ in range(2*n)]
    for i, (_, pref) in enumerate(rules):
        for j in (i, *pref):
            neighbors[n+i].append(j)
            neighbors[j].append(n+i)

    parent, messages = {}, {}
    result = 1
    for root in range(n):
        if root in parent:
            continue
        order = [root]
        parent[root] = None
        for i in order:
            for j in neighbors[i]:
                if j == parent[i]:
                    continue
                assert j not in parent, "Expected a forest of factors"
                parent[j] = i
                order.append(j)
        for v in reversed(order):
            if v < n:
                # Variable sends the product of all incoming child messages.
                values = [1, 1, 1]
                for child in neighbors[v]:
                    if child != parent[v]:
                        for x in range(3):
                            values[x] *= messages[child][x]
            else:
                # Factor sums over the other incident variables. Its own
                # face variable is first. The others are its cost inputs.
                base, pref = rules[v-n]
                variables = neighbors[v]
                values = [0, 0, 0]
                for labels in product(range(3), repeat=len(variables)):
                    extra = sum(x != FREE and x != good
                                for x, good in zip(labels[1:], pref.values()))
                    if (labels[0] == FREE) != (base + 2*extra <= budget):
                        continue
                    weight = z if labels[0] == FREE else 1
                    for i, x in zip(variables, labels):
                        if i == parent[v]:
                            out = x
                        else:
                            weight *= messages[i][x]
                    values[out] += weight
            messages[v] = values
        result *= sum(messages[root])
    return result


def component_counts(faces, extra_edges=(), budget=6):
    """Return {group size: number of such groups} via exact integer packing."""
    # Each coefficient is at most 2**len(faces). Choose a larger base
    # so that there is no carry between powers in the final integer.
    base = 1 << (len(faces)+1)
    value = evaluate(gates(faces, extra_edges, budget), base, budget)
    counts = {}
    size = 1
    while value:
        value, digit = divmod(value, base)
        if digit:
            counts[size] = digit
        size *= 2
    return counts
