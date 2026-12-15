# How a polygon can unlock its neighbor

Two pentagons followed by a hexagon admit eight pairings in the example below. With a branch in one position the groups have sizes **4, 2, 1, 1**. Move its end to a different corner and the groups have sizes **2, 2, 2, 2**. Even the number of groups stays the same. Two random, independently and uniformly chosen pairings can reach each other with probability $22/64$ in the first setup and $16/64$ in the second.

There is an extra simplification here. **Across a shared side the dependence of the two flip costs goes in exactly one direction.** Each group therefore contains all combinations of its movable switches. In play a switch may still need help before it can move.

## Model and result

Start with one simple polygon with at least three sides. Glue each new polygon, also of length at least three, along one existing exposed side with two degree-two endpoints. All its other vertices are new. Optionally attach trees by bridges. Keep the maximum degree at most three and the total number of edges even. Each pair of adjacent polygons shares one side. The graph of faces, linked across their shared sides, is a tree.

Pair up all edges, with the two edges of each pair meeting at a vertex. Use an even budget $K\ge0$. A move rearranges at most $K/2$ pairs, keeping all others fixed. Equivalently the symmetric difference between the two pairings has size at most $K$. One can also require one alternating loop per move, as in [the disjoint-cycle case](HEXAGONS.md). Both rules give the same reachability. The opening example uses $K=6$.

**Theorem.** For $n$ polygons there are $2^n$ pairings, labeled by one bit per polygon. **Any move changing several bits can be replaced by single-bit moves, in any order, with the same budget.** Here cost counts the size of the symmetric difference, twice the number of pairs replaced. For a face $F$ its cost is

$$
c_F = |F| + \#\{\text{third edges directed into a vertex of }F\}.
$$

An edge is directed toward the point where it is paired. The face may change exactly when $c_F\le K$. The cost has the form

$$
c_F=b_F + 2\sum_{G\to F} [x_G\ne p_{GF}],
$$

where $x_G$ is the neighbor bit and $p_{GF}$ is a preferred value. Each shared side gets exactly one arrow $G\to F$ of cost dependence. The arrow describes the cost even if the permission is constant.

Process the faces in any order with every input before its recipient. Give a face the symbol $*$ if its minimum cost is at most $K$, minimizing over already starred inputs and fixing all others at their recorded bits. Otherwise record its original bit. **Two pairings communicate exactly when their records agree.** A record with $j$ stars represents exactly $2^j$ pairings. The graph on these pairings can be missing some single-bit edges of the cube.

## Proof of the reduction

**Pairings and face bits.** As in [the arrow proof](HEXAGONS.md#proof), even incoming degree gives a unique pairing, and choosing the directions off a spanning tree arbitrarily determines the tree edges. Each new polygon of length $L$ adds $L-1$ edges and $L-2$ vertices. Attached trees add equally many edges and vertices. Thus exactly $n$ edges lie off a spanning tree.

Fix a reference orientation. For each face bit equal to 1 reverse all the arrows of that face, canceling double reversals. This preserves incoming parities. For any nonempty subset of faces, the last one added among them has a new edge absent from every earlier one. At least that edge changes. The $2^n$ choices are therefore distinct and exhaustive.

**Why one face at a time suffices.** Take the faces whose bits differ. In each connected cluster of $k$ such faces the reversed edges form a simple outer boundary of length

$$
\sum_{F\text{ in cluster}} |F|-2(k-1)\ \ge\ k+2.
$$

Indeed, starting at its earliest face, each subsequent face replaces one boundary edge by a new path. Distinct clusters have disjoint vertices because at most two faces meet at a vertex and those two share a side.

On a reversed boundary each vertex contributes one edge to the matching difference if its third edge is absent or points out. It contributes two if the third edge points in, because that edge changes partners. This works also for an unreversed internal chord. Its head contributes the detour at only one end. Each boundary gives one alternating loop, as in the disjoint-cycle proof.

For a cluster of $k$ faces, all vertices remain on its boundary. Every internal shared side is an unreversed chord, contributing one detour at its head. There are $k-1$ such sides because the cluster is a tree. Let $e$ count all other incoming detours, from edges outside the cluster. The loop cost is therefore

$
D = \sum_{G\text{ in cluster}} |G|-(k-1)+e.
$

Fix a member $F$ of the cluster and consider any intermediate state after reversing a subset of the selected faces. At vertices of $F$ shared with another face of this cluster, there are at most two detours per shared side, so at most $2(k-1)$. All other third edges at $F$ are unchanged by the selected faces. Their incoming contributions are included in $e$. Thus reversing $F$ alone at this stage costs at most

$
|F|+2(k-1)+e \ \le\ D,
$

since every other face has at least three sides. This holds for every partial order of execution and each cluster. It proves the replacement claim. Single-face reversals themselves are single alternating loops, so either move convention yields the same components. This argument bounds each step separately. The total number of steps may increase.

When all faces have at least four sides, any cluster of at least two faces costs at least $4k-(k-1)\ge7$. Thus at budget six all actual moves in this narrower family already change a single bit. The examples below are in that family.

**Why influence is one-way.** A bridge has a fixed arrow. At the two endpoints of a side shared by $F$ and $G$, the two third edges seen by $F$ belong to $G$ alone. Their other endpoints cannot be on $F$ and no later face can be glued at these already saturated vertices. Only the bit of $G$ can change these two arrows. If one points in and one out, their contribution is always 1. If both point the same way relative to the two vertices, their contribution switches between 0 and 2.

Conversely consider the two edges of $F$ seen from $G$. Over the shared side's two vertices the sum of all incoming degrees is even. The shared side contributes exactly one. Thus the two third-edge counts have opposite parity. Exactly one is constantly 1, and the other is 0 or 2, proving the one-way rule. Add all constant contributions to $|F|$ to get $b_F$.

## Why the records give entire groups

The directed dependencies have no cycles since the face graph is a tree and every side has a single direction. The following argument also works for arbitrary binary gates on a directed acyclic graph, if each gate uses only predecessor bits and ignores its own bit.

Build the system in an order with earlier inputs. Assume inductively that every group of the existing prefix consists of all assignments to its stars with its other bits fixed. On adding a bit we have two identical copies of each old group, since earlier moves ignore the new bit. If any assignment in a group enables the new bit, one edge links those copies. Their union is connected and the new bit is a star. Otherwise they stay separate, with that bit frozen at 0 or 1. No edge joins two old groups. The induction starts with one empty assignment. The displayed cost rule lets us decide existence by using all preferred settings among starred inputs at once. This proves the classification and sizes.

The local gates are also unate on an undirected tree. The general [switch theorem](../reversible-switches/SWITCHES.md#sharp-distance) gives a connecting sequence of at most $4k-5$ single-face changes when $k\ge2$ faces are movable in the group. For zero or one movable face, zero or one change suffices, respectively. This is an upper bound for polygon trees. The examples proving sharpness in general use more than two symbols. Its abstract statement has a Lean proof. The polygon reduction and this counting argument have written proofs.

## Counting without listing pairings

Let $P(z)$ sum $z^j$ over consistent records with $j$ stars. Each consistent record occurs by the preceding induction. Thus

* $P(0)$ counts isolated pairings and $P(1)$ counts groups.
* $P(2)=2^n$ counts all pairings.
* $P(4)$ counts ordered pairs of pairings in the same group, including equal pairs.

Use three labels $0,1,*$ for each face. Its local factor takes its label and its incoming labels. It vanishes if the star rule fails, equals $z$ for an allowed star, and equals 1 otherwise. In evaluating the rule, only a fixed unfavorable input adds 2. The sum over all labelings of the product of these factors is exactly $P(z)$.

Make one node for each variable and one for each factor. Link each factor to its own variable and its inputs. Contracting the own-variable links recovers the face tree. This incidence graph is itself a tree, since it is connected with $2n$ nodes and $2n-1$ links. When $b_F>K$ the face is always frozen and all input links can be dropped, leaving a forest. Every remaining factor has at most $\lfloor K/2\rfloor$ inputs because its face has length at most $K$ and shared sides have disjoint endpoints.

Sum from leaves to roots. Each message gives the subtotal below an edge for each of the three possible labels on its variable. A variable multiplies child messages at the given label. A factor multiplies by its local weight and sums over its other variables. The subtrees are disjoint, proving the recursion by induction. Sum the three values at each variable root and multiply across trees. At budget six each factor uses at most $3^4$ assignments. For any fixed budget, after building the rules, evaluating at fixed $z$ takes $O(n)$ arithmetic operations. Large integers still have a bit cost.

[The implementation](fused.py) also recovers all coefficients at once by choosing $z=2^{n+1}$. Each coefficient is at most $2^n$, so the base-$z$ digits give the full distribution with no carries. This choice uses larger integers.

## Checkable example and evidence

The [historical review](POLYGON_PRIOR_ART.md) identifies the precedent for local one-way influence, the directed acyclic planning result and the general counting method. The geometry here fixes the direction across all states and permits every order of single-face moves within the same budget.

Take the cyclic vertex lists $A=(0,1,2,3,4)$, $B=(0,1,5,6,7)$ and $C=(5,6,8,9,10,11)$. Add two leaves, one at 2 and the other at 11 or 7. With the first pairing in [the checker](check_fused.py) as the zero setting, write $a,b,c$ for the corresponding bits.

| Second leaf | Cost at A | Cost at B | Cost at C | $P(z)$ |
| --- | --- | --- | --- | --- |
| 11 | $6+2b$ | $6+2c$ | 8 | $z^2+z+2$ |
| 7 | $6+2b$ | 8 | $8-2b$ | $4z$ |

For the first row, when $c=0$ both other bits can move. From $b=1$ a change of $a$ alone requires flipping $B,A,B$ in that order. When $c=1$, bit $b$ is frozen. Its value 0 allows $a$ to move and its value 1 blocks $a$. In the second row, $b$ is frozen and exactly one other bit is free.

Tests on 2,125 labeled patches found 28,586 pairings and 11,037 groups. The examples include chains of one to four polygons of lengths 4–7, selected turns, and a hexagon with three neighbors. Attachments are chosen by parity, with selected positions on larger patches. The checker enumerates actual edge pairings, compares every short move and group, then compares the full distribution and four evaluations with a separate calculation starting from the graph. It finds 1,713 patches with state-dependent permissions and 1,275 with unequal group sizes.

[The second checker](check_budgets.py) includes triangles. It checks every even budget from zero through the total edge count on 552 labeled inputs, giving 5,528 distributions. It measures the cost of every possible intermediate single-bit step for 38,208 distinct pairs differing at multiple faces. All satisfy the per-move inequality. The chains have up to four faces of lengths 3–6 with internal lengths at least four. Branched examples have a hexagon and three neighbors. Both sparse and dense selections of leaves are used.

This builds on the [line-graph count and dimer arrow literature](HEXAGONS.md#relation-to-earlier-work). See also [Misguich, Serban and Pasquier, figures 9 and 14](https://arxiv.org/pdf/cond-mat/0302152#page=6) on ladders and local loops. Reversible updates in acyclic order have precedents in planning, including the discussion of Williams and Nayak in [Brafman and Domshlak, §2.1](https://arxiv.org/pdf/1106.5256#page=6). The points to compare further are the one-way cost rule, the precise short-move reduction and the resulting distribution. Historical priority is open.
