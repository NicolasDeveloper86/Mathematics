# One equality sign joins arbitrarily many groups

[Try the eight-cell puzzle offline](colors.html). Color a row of eight cells with three colors. Fix the ends to the same color. An equals sign requires its two neighbors to match. All other neighboring cells must differ. A move may recolor one cell or two consecutive cells, leaving every rule true.

| Positions of the two equals signs, counting gaps from 1 | How many colorings? | Sizes of reachable groups |
| --- | ---: | --- |
| 3 and 6 | 10 | 5 and 5 |
| 4 and 6 | 10 | 10 |

Every interior cell can change in each of these groups. **There is no frozen interior cell that separates the groups.** The obstruction is a number attached to the entire row.

Draw the three colors around a circle. Read left to right. Each unequal pair takes one clockwise or counterclockwise step. There are five such steps. To get back to the starting color you need either one clockwise step or four. There are five ways to put the lone step of either kind.

Adjacent opposite steps can trade places by changing the block between them. Turning three clockwise steps into three counterclockwise steps connects the two groups because each triple goes all the way around. This needs two consecutive interior blocks to fit within one move. In the first layout every such pair of blocks takes at least three cells. In the second, cells 2 and 3 provide room. You can bring the required steps there, change them, then move them anywhere.

## Exactly which colorings communicate?

Use $q\ge 3$ colors around a cycle, numbered modulo $q$. An active gap requires one step in either direction, an equality gap requires no change. Only for three colors does an active gap simply mean different colors. Prescribe both ends, with colors $a,b$. A move may change any subset of an interval of at most $B\ge1$ consecutive cells. The old and new states must both be legal. This is a simultaneous move.

Group cells joined by equality gaps into blocks, weighted by their physical lengths. There are $d+1$ blocks if there are $d$ active gaps. A state is a string of $d$ signs, starting at $a$, and ending at $b$. If $p$ signs are positive then $2p-d\equiv b-a\pmod q$. The total is

$$
\sum_{\substack{0\le p\le d\\2p-d\equiv b-a\pmod q}}\binom{d}{p}.
$$

This is a bijection since the two directions are distinct. It includes $d=0$, when only equal endpoints work. The count forgets all block widths.

**Anchors.** The end blocks and all blocks wider than $B$ have immutable colors. Record them. A legal change to a block changes all its cells at once. Thus a move cannot change blocks on both sides of an interior anchor. Work separately between successive anchors, keeping both colors fixed.

In such a segment let $s$ be its number of steps. Let $m$ be one plus the largest number of consecutive interior blocks whose total width is at most $B$, allowing the empty choice. Thus $1\le m\le s$. Put $r=q/\gcd(q,2)$.

**Theorem.** Two states communicate exactly when they agree on all anchor colors and, in each segment with $m<r$, on the number of positive steps. In a segment with $m\ge r$ any two strings with the given endpoints communicate.

**Proof.** A pair of consecutive opposite signs can be swapped by changing only their common block. Every interior block fits individually. It follows by adjacent swaps that every ordering with a fixed number of plus signs is reachable.

A move touches a span of at most $m-1$ interior blocks and can affect at most $m$ steps, including steps at the ends of that span. Thus it changes the plus count by at most $m$. Endpoint agreement forces this change to be a multiple of $r$, proving the obstruction when $m<r$.

If $m\ge r$, choose $r-1$ successive interior blocks fitting one move. When there are at least $r$ plus signs, bring $r$ of them to the steps across this window. Reverse all $r$ signs in one move. The exterior colors stay fixed because $2r$ vanishes modulo $q$. The reverse operation increases the count by $r$. All allowed counts in the segment form one progression of stride $r$, so these moves suffice. Concatenating the segment paths proves the theorem. $\square$

For a given state its group size is the product of the segment group sizes. In a segment below threshold the factor is $\binom{s}{p}$. At or above threshold use the entire segment count from the displayed formula with its own endpoints and $d=s$. With no segments the empty product is 1.

## One sign moving one space

Use three colors, equal ends and $B=2$. For any integer $h\ge0$ take $9h+8$ cells. The two end blocks have width 1. Between them put $3h+2$ copies of the pair of widths $(1,2)$. Thus $d=6h+5$. No two interior singletons are consecutive. The capacity is 2 and the threshold is 3. The allowed plus counts are

$$
1,4,7,\ldots,6h+4,
$$

so there are $2h+2$ groups. Each count has both signs available. To change any chosen interior block within any group, arrange opposite signs around it and swap them.

Move the equality at gap 3 to gap 4. The first four interior widths change from $(1,2,1,2)$ to $(1,1,2,2)$. Everything else stays in place. Now $m=3$, hence **one group**. For $h=1$ this is a 17-cell puzzle with groups of sizes $11,330,330,11$ joining into a single group of 682. The total and the mobility of every interior cell agree in both layouts.

## Exponentially many groups with wider blocks

If multiple signs move and frozen blocks are allowed, take $4h+4$ cells for $h\ge1$, with the same three colors, ends and move budget. Write powers of lists for repetition. Use these full lists of block widths, including the ends.

* $(1,1,1),(2)^{2h},(1)$ gives one group because the first two interior singletons fit together.
* $(1),(1,3)^h,(1,1,1)$ gives $3^h$ groups. The $h$ triples are frozen. Any assignment of their colors works. The first $h$ segments have two steps each. For each endpoint pair their plus count is unique and the segment is connected. The last segment has three steps and capacity 3, so every pair of ends is possible and the segment is connected.

Both have $d=2h+3$ active gaps and $(2^d-2)/3$ states. Indeed the number $A_j$ of $j$-step walks returning to the starting color satisfies $A_0=1$ and $A_{j+1}=2^j-A_j$, since each walk ending elsewhere has exactly one step back. This gives $A_j=(2^j+2(-1)^j)/3$.

## Arbitrary steps in a finite abelian group

Let the colors now be elements of a finite abelian group $G$. At each active gap add one element of a fixed set $S\subseteq G$. As before equality gaps have increment zero. Even if zero belongs to $S$, only the designated equality gaps are contracted. The solution count is the number of length-$d$ words over $S$ of sum $b-a$.

For a segment of $s$ steps with ends $u,v$, use a smaller graph. Its vertices are the multiplicities $z_t$ of individual increments $t\in S$, subject to

$$
z_t\ge0,\qquad z_t\in\mathbb Z,\qquad
\sum_{t\in S}z_t=s,\qquad \sum_{t\in S}z_t t=v-u.
$$

Join distinct vectors $z,z'$ if $\frac12\sum_t|z_t-z'_t|\le m$.

**Theorem.** With the anchor colors fixed, the component of each segment is specified exactly by the component of its multiplicity vector in this smaller graph. Its size in physical rows is the sum of $s!/\prod_t z_t!$ over vectors in that component. Multiply sizes over segments.

**Proof.** Each move changes at most $m$ steps, hence satisfies the distance bound. Conversely any two adjacent steps can be swapped by recoloring one block, since their sum is unchanged. For one edge of the smaller graph cancel all common steps. The two remainders have equal lengths at most $m$ and equal sums. Permute one remainder into a window fitting that many steps, replace it by the other and permute again. This realizes the edge. The multinomial coefficient counts the orderings at each vector. $\square$

[The product version](PRODUCT.md) handles a class of systems in which the order of steps matters and finds the least capacity sufficient for all lengths and endpoints.

## Evidence and precedents

The [historical comparison](ROW_PRIOR_ART.md#fixed-endpoints-and-colors-on-a-circle) separates the established winding and factorization arguments from the example of moving one equality by a single space.

[The checker](check_colors.py) builds solutions directly on cells, connects two when their changed cells fit an allowed interval, and compares entire partitions with the theorem. It checks every gap pattern, right endpoint and budget from 1 through the row length for 1–8 cells and $q=3,4,5,6$, fixing the left endpoint by rotation. This gives 32,274 cases, including empty ones. Two additional group systems through six cells give 4,173 cases. It also tests the eight- and seventeen-cell examples and the exponential family for $1\le h\le4$. These are checks of a written proof. There is no Lean formalization of this section.

Winding as a recoloring obstruction is familiar, for instance in [Cambie et al., *Reconfiguration of List Colourings*, p. 14](https://arxiv.org/pdf/2505.08020#page=14). [Matsushita, *Fundamental Groups of Neighborhood Complexes*, Remark 3.1 and Example 3.4](https://www.ms.u-tokyo.ac.jp/journal/jms240302.pdf#page=10) gives closely related thresholds on cycles in a walk homotopy allowing insertion and removal of backtracks. The distance on multiplicities is the equal-length factorization distance studied by [García Barroso, García-Marco and Márquez-Corbella, §4](https://arxiv.org/pdf/2007.05567#page=12). Here the walk has fixed length and each gap has a physical location. The feature to compare is how a single sufficiently wide window anywhere in a segment realizes a global move rule, together with the one-space displacement family.
