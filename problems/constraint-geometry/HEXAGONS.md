# Moving one endpoint can freeze every pairing

Take four separate hexagons in a row. Join each neighboring pair by a two-edge path, and place one more two-edge path at each end of the row. On each hexagon connect these paths at opposite corners. The two outermost points are the left and right terminals. Add two short branches, each a single edge ending in a new leaf.

Pair up all 36 edges so the two members of each pair meet at a point. You may rearrange two or three pairs at a time. The goal is to find out how many other pairings you can reach.

| Where the branches attach | Pairings | Connected groups | Pairings in each group |
| --- | ---: | ---: | ---: |
| Both at the left terminal | 16 | 1 | 16 |
| One at each terminal | 16 | 16 | 1 |

In the second row **every pairing is frozen**. Allowing a move involving four pairs reconnects all 16. This works for a chain of any positive length. With 20 hexagons, the same change takes one group of 1,048,576 pairings to 1,048,576 groups of one.

For a fixed physical layout, install one permanent branch on the left and one optional branch at each terminal. Enable exactly one of the optional branches. Pair only the active edges. The switch selects the problem before play starts and stays fixed during all moves. Thus the two settings use the same underlying equipment and the same number of active edges. Their sets of active edges differ.

The explanation is a parity rule. When the branches are at opposite ends, each hexagon has to take part in the pairing on both sides. Changing its internal pairing now takes four pairs instead of three. This also explains precisely what happens when the chain branches into a tree.

## The model and move budget

Let $H$ be a finite connected simple graph with an even number of edges. A state partitions its edges into pairs of incident edges. Equivalently it is a perfect matching of the **line graph** $L(H)$, whose vertices are the edges of $H$ and whose edges join incident members of $H$.

A move replaces the matched edges of a single alternating cycle of $L(H)$ by its other half. The budget $k$ bounds the length of this alternating cycle. A move of length $2j$ replaces $j$ pairs. For $k=6$ this is exactly the rule in the example. The symmetric difference of two perfect matchings splits into vertex-disjoint alternating cycles of length at least four, so changing two or three pairs at once gives just one cycle.

## Theorem for graphs made of cycles and bridges

Assume $H$ has maximum degree at most three and is a **cactus**, meaning each edge lies on at most one simple cycle. Distinct cycles are vertex-disjoint because a shared vertex would have degree at least four. Every edge outside the cycles is a bridge, an edge whose removal disconnects the graph.

For each cycle $C$ inspect every bridge incident to $C$. Delete that bridge and count the edges in the component **away from** $C$, excluding the deleted bridge. Let $a_C$ be the number of these counts that are even, including zero. Define

$$
w_C = |C|+a_C.
$$

**Theorem.** If $H$ has $m$ cycles, there are $2^m$ pairings. Each cycle contributes one binary choice. Changing exactly that choice takes a single alternating flip of length $w_C$, independently of all the other choices. These are all possible single-cycle flips. If $b$ cycles satisfy $w_C>k$, then

$$
\text{number of components}=2^b,\qquad
\text{size of each component}=2^{m-b}.
$$

Two pairings can reach each other exactly when they agree on the $b$ choices above budget. Each component is an $(m-b)$-dimensional hypercube, the graph of bit strings joined when just one bit changes.

### Proof

**1. Encode pairings by arrows.** Point each edge of $H$ toward the vertex at which it is paired. At each vertex the number of incoming edges is even. Conversely an orientation with even incoming counts gives a unique pairing, because zero and two are the only possible incoming counts under the degree bound.

Such orientations exist. Choose a spanning tree, direct the other edges arbitrarily, and work from the leaves of the tree toward its root. At each nonroot vertex the edge to its parent has just one direction that makes the incoming count even. The root works automatically since the total of all incoming counts equals the even number of edges. Removing one edge of each cycle leaves a spanning tree, so there are exactly $m$ free choices.

**2. Determine the fixed directions.** For a bridge, sum the incoming counts over the component on one side of the cut. Each internal edge contributes one, and the bridge contributes one precisely if it points into that side. Their sum is even. Thus the bridge points **toward** $C$ exactly when the edge count on the far side is even. The number of bridge arrows entering $C$ is $a_C$. Summing the incoming counts on the vertices of $C$ gives $|C|+a_C$, so $w_C$ is even.

**3. Determine the variable directions.** Reversing all arrows of one cycle preserves every incoming parity. Starting from a single orientation, these independent reversals produce $2^m$ different orientations. By step 1 these exhaust the possibilities. One can read the bit for each cycle from the direction of any designated edge of that cycle, relative to a reference orientation.

**4. Measure a flip in the actual pairing.** Read the cycle edges in order as vertices of $L(H)$. At a vertex of $C$ without an incoming bridge, the two cycle edges both point in or both point out. On reversal they gain or lose their pair. This contributes one edge to the symmetric difference in $L(H)$.

At a vertex with an incoming bridge, exactly one of the two cycle edges points in. Reversing the cycle changes which one is paired with that bridge. Here the difference in $L(H)$ takes a two-edge detour through the vertex representing the bridge. Each detour adds one to the length. These segments join in cyclic order to give a single simple alternating cycle of length $|C|+a_C$.

Different original cycles use disjoint vertices in these alternating cycles. Even a bridge joining two cycles can point into only one of them. Thus if several bits change, the matching difference is the disjoint union of those alternating cycles. A single-cycle move changes precisely one bit, and its cost is fixed. This proves the theorem. $\square$

## A path rule for two branches

Start with a finite tree $T$. Replace some nodes by hexagons, keeping the others as ordinary junctions. Replace each tree edge by a path of length two between the corresponding nodes. Add two pendant edges at nodes $s,t$, which may be equal. A pendant edge ends at a new leaf. Use distinct hexagon vertices for all attachments at that hexagon and keep every ordinary junction at degree at most three. Count a path from a node to itself as including that node.

**Path rule.** With budget six, the frozen bits are exactly the hexagons on the unique path from $s$ to $t$ in $T$. If this path contains $b$ of the $m$ hexagons, there are $2^b$ groups of size $2^{m-b}$. Budget eight gives one group.

**Proof.** The total edge count $6m+2|E(T)|+2$ is even. Each pendant points into its host node. At the middle of each two-edge connector both arrows point in or both point out. Mark a tree edge when its connector points into both host nodes.

At every node the number of incident marked tree edges plus the number of pendants there is even. For a hexagon this follows by summing the incoming counts over its six vertices. Cutting a tree edge and summing this parity over either side shows that the edge is marked exactly when that side contains an odd number of pendants. Those edges form the path from $s$ to $t$.

Each hexagon on the path has two incoming attachments, counting pendants, and each other hexagon has zero. This includes a path consisting of one hexagon with both pendants. The costs are eight and six respectively. Apply the theorem. $\square$

In the opening example both terminals are ordinary junctions. The path contains either no hexagons or all four. Placing both branches on the same **hexagon** would freeze one bit, which explains why the terminals matter.

## Limits and checks

**Counterexample to extending the budget-eight claim to any number of branches.** Put four pendants on four different vertices of a single hexagon. There are still two pairings, but all four pendants point inward and the only alternating cycle has length ten. Budget eight leaves two isolated states. Odd cycles also fit the theorem. A triangle with one pendant has two pairings related by a four-edge flip.

Run this command at the repository root with Python 3.10 or later.

~~~sh
python -B problems/constraint-geometry/check_hexagons.py
~~~

The [checker](check_hexagons.py) constructs the line graph from incidences, enumerates perfect matchings by backtracking, and measures actual pair differences. Only after finding the components does it compare them with the path rule. It checks that every predicted free hexagon gives its six-edge perimeter, and that allowing eight edges gives the same set of disjoint bit changes at every state.

| Two-pendant family | Instances | Pairings examined | Components at budget six |
| --- | ---: | ---: | ---: |
| End junctions, 1 through 8 hexagons, both settings | 32 | 2,040 | 1,036 |
| All nodes hexagons, trees on 1 through 7 nodes | 1,000 | 96,444 | 8,836 |
| Mixed hexagon and junction trees through 5 nodes | 2,534 | 17,532 | 7,270 |
| Total | 3,566 | 116,016 | 17,142 |

The last two families use one representative of each unlabelled tree shape, all applicable node assignments and all permitted unordered pendant placements with repetition. Each family tests two orders of ports on each hexagon, applied uniformly across the instance. These counts include symmetric repeats. Other port orders are covered by the written proof.

A separate check inspects the connectedness of each matching difference, so two disjoint four-cycles cannot be counted as one eight-cycle. It tests 252 single polygons of lengths 3 through 8 with all pendant subsets giving an even total, and 72 ordered polygon pairs of the same length range linked by paths of length 1 through 4 with an even total. It checks all single-cycle costs in each example.

## Relation to earlier work

The [detailed review](POLYGON_PRIOR_ART.md#the-closest-local-match) traces the hexagon cost to the dimer literature and compares the bridge rule and branch-placement example.

The total count is a special case of the [line-graph theorem of Dong, Yan and Zhang](https://doi.org/10.1016/j.dam.2012.10.032), restated by [Došlić and Podrug, Theorem 1](https://www.grad.hr/crocodays/proc_ccd4/Doslic.pdf#page=4). The [earlier grid note](../a403080/LINE_GRAPH.md) explains the same arrow method.

The arrow representation and the extra cost of detours have physical precedents. [Misguich, Serban and Pasquier, pp. 1–2](https://arxiv.org/pdf/cond-mat/0204428#page=2) describe the Elser–Zeng arrows and kagome loops of lengths 6, 8, 10 and 12. [Hao, Inglis and Melko, p. 2](https://arxiv.org/pdf/1403.3982#page=2) note that three-dimer motion preserves the number of perfect hexagons on the kagome lattice. These lattices can have cycles sharing edges. Our disjoint-cycle argument depends on the cactus and degree hypotheses.

[Tratnik and Ye, Theorem 3.5](https://arxiv.org/pdf/1710.00761#page=6) embed components of certain face-flip graphs on surfaces as induced subgraphs of hypercubes. Here the entire component is a cube and its dimension follows from the bridge counts for a length budget.

The 15 December 2026 search used combinations of *line graph*, *cactus*, *perfect matching reconfiguration*, *resonance graph*, *P3 decomposition*, *dimer flips* and *perfect hexagons*. It did not locate the exact bridge-cost formula and two-terminal construction together. The result is an elementary consequence of familiar ideas. The search covered accessible papers and indexed results, with incomplete coverage of books and subscription literature. Historical priority remains open. This extension has a written proof and finite checks. The Lean proofs in the earlier grid project concern a different graph family.
