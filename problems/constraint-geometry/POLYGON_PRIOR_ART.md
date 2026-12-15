# Polygon pairings and earlier work

*15 December 2026. Comparison of [separate cycles](HEXAGONS.md) and [polygons glued along sides](FUSED.md).*

**The local effect has a strong precedent.** In 2003 physicists already observed a parity rule that makes one face change its neighbor's flip cost in one direction at a time. The distinctive part worth checking further is how the geometry of a tree of polygons makes that direction permanent, how a limit on the number of pairs changed affects reachability, and how to count the resulting groups. I found no exact match for the full classification in the sources below. Historical priority remains open.

## Which parts are already explained?

| Claim | Assessment |
| --- | --- |
| There are $2^n$ pairings for $n$ independent cycles. | Exact specialization of older results. |
| A hexagon costs six plus its inward arrows. Flipping adjacent hexagons affects exactly one of the two costs. | Explicit length formula and equivalent parity argument in the physics literature. |
| In a cactus each cycle has fixed cost. A branch relocation can change a single group into $2^n$ isolated states. | Short deduction from the arrow method plus bridge parity. The particular two-terminal family was not located. |
| On a tree of fused polygons every multi-face move can be decomposed within the same budget. | A classical chord argument gives a route once we identify the right chord. The stronger assertion for **every order** requires a further estimate. |
| The direction of cost dependence stays fixed. We can read off all components and their size distribution for every budget. | The permanent direction and the reduction to a directed tree are the central geometric steps. Once given the reduction, earlier planning and counting algorithms apply. |

## Count and arrow coordinates

A pairing of incident edges of $H$ is a perfect matching on the line graph $L(H)$. For a connected graph with an even number of edges and degree at most three, [Dong, Yan and Zhang (2013)](https://doi.org/10.1016/j.dam.2012.10.032) give the relevant count. The precise version including leaves is in [Došlić and Podrug, Theorem 1, p. 12](https://www.grad.hr/crocodays/proc_ccd4/Doslic.pdf#page=4). Its exponent $|E|-|V|+1$ is the number of polygons in both constructions. Without leaves, [Yan and Zhang (2009), Theorem 2.4](https://arxiv.org/pdf/0906.3873#page=4) already gives the equivalent exponent $1+n_3/2$, with $n_3$ the number of degree-three vertices. This follows from the degree sum.

[Misguich, Serban and Pasquier (2002), p. 2](https://arxiv.org/pdf/cond-mat/0204428#page=2) credit Elser and Zeng for the kagome arrow representation. Their [2003 paper, §III and Figs. 5–9](https://arxiv.org/pdf/cond-mat/0302152#page=5) describes the construction for trivalent lattices. Put a site on each original edge and join sites incident to the same vertex. The arrow selects the end where the edge is paired. Reversing the arrows around a face changes a single face variable.

## The closest local match

In [Misguich, Serban and Pasquier (2003), §§V.A–B.1, Figs. 12–13 and eq. (12)](https://arxiv.org/pdf/cond-mat/0302152#page=8), the loop length around a hexagon is $12-n_{\rm out}=6+n_{\rm in}$. Their sign is $(-1)^{n_{\rm out}/2}$. Flipping a neighboring face reverses two relevant arrows, so the change in $n_{\rm out}$ can only be $0$ or $\pm2$. A sign change is therefore **equivalent** to a cost change. At the two common corners, the four external arrows contain an odd number pointing out. One pair is mixed, the other uniform. They use this to show that exactly one neighboring sign changes. [Footnote 59](https://arxiv.org/pdf/cond-mat/0302152#page=24) extends their sign formula to the family of lattices under consideration.

At a fixed configuration this is precisely the direction-of-influence calculation in the polygon proof. On the full kagome lattice other faces can alter those arrows. In our geometry, a shared side has both endpoints saturated at degree three and no third polygon can meet either endpoint. Each relevant pair reverses together under a single neighboring bit. Its mixed or uniform status is therefore **constant over all pairings**. Each shared side acquires a fixed direction, and the underlying face tree rules out directed cycles. A change of cost need not change whether a move fits a given budget.

In the cactus case the external edges are bridges. Summing the indegree parity on the far side fixes their directions. This explains the static cost and the two-terminal path rule with very little additional machinery. For a single hexagon with 0, 2 or 4 direct leaves, [direct pairing enumeration](check_hexagons.py) gives two states in each case, at respective difference lengths 6, 8 and 10.

## Short loops versus arbitrary orders

[Dyer and Müller, proof of Theorem 1, Fig. 4](https://arxiv.org/pdf/1705.05790#page=6) split an alternating even cycle along a chord joining vertices at odd distance. The two shorter even cycles can be flipped successively. Their theorem concerns four-edge switches. Its chord step applies at any length.

Here is the additional observation needed to use that step. In a connected cluster of two or more changed faces, choose an internal shared side $e$. Its vertex in $L(H)$ appears on the alternating loop by the detour at its head. At its tail the two boundary edges are consecutive vertices of the loop, because $e$ points away. Both are joined to the vertex for $e$ in $L(H)$. Neither is its neighbor on the loop, since the neighbors there are the two edges at the head. Exactly one of these two chords has odd span. Splitting and repeating on any multi-face loop therefore gives **some** sequence of single-face moves within the budget.

That argument does not freely prescribe the order. [The cluster inequality](FUSED.md#proof-of-the-reduction) bounds the cost of each chosen face after **any subset** of the others has changed. As a check, glue triangles $(0,1,2)$ and $(0,1,3)$ and add a leaf at 2. The four pairings have six unordered pairwise costs $4,4,4,6,6,6$. Two of the six-edge differences reverse both faces. The [all-budget checker](check_budgets.py) confirms either order works. The example also shows why an actual move need not be a single face.

[Røising and Zhang, Lemmas 2.1–2.2 and Appendix C](https://arxiv.org/pdf/2303.04817#page=5) reduce cycles using specified ring exchanges on Archimedean lattices. Their aim is a sufficient collection of moves for connectivity. [Tratnik and Ye, Theorem 3.5](https://arxiv.org/pdf/1710.00761#page=6) obtain induced hypercube embeddings for components using a prescribed set of even faces. Here an arrow reversal can detour through several faces of the line graph. Which single-bit edges are present can vary across a group.

## What follows once the geometry is reduced

**Directed acyclic case.** For each enabling assignment of predecessor bits, introduce two actions, one for each direction of the bit change, with identical conditions on the predecessors. This is a symmetrically reversible instance of the planning class 3S. [Giménez and Jonsson (2007), algorithm, Lemma 1 and proof of Theorem 2](https://cdn.aaai.org/ICAPS/2007/ICAPS07-020.pdf#page=5) show how to change a movable variable while restoring its predecessors, then set goal variables in reverse topological order. Thus each component contains every assignment of the mobile bits once the frozen ones are fixed. The abstract binary acyclic result follows from prior work. This substitution can require many explicit actions for a compactly specified gate.

This comparison does **not** dispose of the [general switch theorem](../reversible-switches/SWITCHES.md). Two switches may each require the other to be on. They give components of sizes 1 and 3. The undirected graph is a tree with one edge, while the directed dependencies form a two-cycle. The independent-assignment conclusion fails, and the switch theorem only requires equality of frozen records for reachability.

**Counting.** Given the three-symbol local rule, the computation of $P(z)$ is a direct application of [Kschischang, Frey and Loeliger (2001), *Factor Graphs and the Sum-Product Algorithm*, pp. 498–508](https://www.cise.ufl.edu/~arunava/Teaching/cap6617sp21/Readings/frey2001factor.pdf#page=11). Use the polynomial semiring with nonnegative integer coefficients and sum over all labels. What needs proving in this application is that the factors enforce exactly one labeling per component and form a forest. The [two-pentagon example](check_fused.py) gives $P(z)=z^2+z+2$ or $4z$. Both give eight states at $z=2$ and four groups at $z=1$, while $z=4$ distinguishes 22 versus 16 ordered reachable pairs.

## Search record and limits

Searches combined *perfect matching reconfiguration*, *bounded length alternating cycles*, *switch chain odd chord*, *line graphs*, *pendent edges*, *P3 decomposition*, *cactus*, *resonance graph*, *catacondensed systems*, *kagome arrow representation*, *loop length*, *frustrated ladder*, *ring exchange*, *3S symmetrically reversible* and *sum-product algorithm*. I followed the dimer references back to the 2002 account and checked the later Archimedean lattice comparison. I used accessible papers and preprints, the Dong et al. abstract plus the cited exact restatement, and indexed results. The original 1993 Elser–Zeng paper was not independently checked. Coverage of books, paywalled articles, chemical graph theory, informal notes and code is incomplete. A useful further lead is a result on length-restricted flips for line graphs of subcubic outerplanar graphs under another name. No first-discovery claim follows from this search.
