# When the order of the steps matters

Imagine a row of cards. Each card shows a permutation of three objects. A bond either copies the previous card or swaps two of its objects. The two end cards are fixed. You may redraw a short interval if all the rules still hold afterward.

Even when the swaps do **not** commute, one roomy interval can do the work of many. In the general model below, a change that fits somewhere between two fixed cards can be carried out anywhere between them, possibly in several moves. The proof explains which rule lets us transport a change. A six-card counterexample shows why that rule matters.

The results here have written proofs. The interval theorem also has finite tests. Historical priority is open. For the simpler case of walking around a circle, see [the coloring problem](COLORS.md).

## Model

Use a finite group $G$ of colors and a nonempty set $S\subseteq G$ of allowed steps. A copy bond keeps the color. On a step bond we go from $g$ to $gx$ for some $x\in S$. Group products are ordered from left to right along the row. For permutations, $xy$ means apply $y$ first, then $x$.

Contract each run of copy bonds into one block. Write $w_0,\ldots,w_d$ for the block widths in original cells. With fixed endpoint colors $a,b$, legal rows correspond bijectively to words

$$
x_1\cdots x_d,\qquad x_i\in S,\qquad x_1\cdots x_d=a^{-1}b.
$$

Indeed, the color at block $j$ is $a x_1\cdots x_j$, and successive block colors recover the steps uniquely. This also works when $S$ contains the identity. The block boundaries come from the bond rules. **The count is independent of the widths** for fixed $d,a,b,S$.

A move redraws an interval of at most $B$ consecutive original cells, with $B\ge 1$. The resulting row must obey the rules, and the endpoints stay fixed. Call the endpoint blocks and every block wider than $B$ **anchors**. An anchor cannot change color because changing any block requires redrawing the whole block.

Between consecutive anchors $u,v$ define the **capacity**

$$
m=\max\biggl\{j-i:\ u\le i< j\le v,\quad
\sum_{i<k<j}w_k\le B\biggr\}.
$$

One more step than the number of interior blocks fits because the two bounding colors remain in place. Adjacent anchors give $m=1$. If there is a single block there is no segment to test.

## The interval theorem

Assume the allowed steps are stable under conjugation by one another,

$$
x,y\in S\quad\Longrightarrow\quad xyx^{-1}\in S.
$$

For example, any swap of two objects stays a swap after renaming the objects. As $S$ is finite, each such conjugation permutes $S$. Conjugation by $x^{-1}$ therefore also preserves $S$.

**Theorem.** Two legal rows communicate exactly when they agree on all anchor colors and the following word test succeeds on every segment. In the segment's word, repeatedly replace any consecutive string of at most $m$ steps by a string of the same length and the same ordered product. The test succeeds if one word can be turned into the other. Thus only the capacity and the number of steps matter within each segment, once the anchor colors are given.

**Proof, from cells to words.** No interval of width at most $B$ can change blocks on opposite sides of an interior anchor. If a move changes blocks from $i+1$ through $j-1$, choosing the first and last changed blocks as the extremes, the whole span fits. The colors at $i,j$ agree before and after, so the product of the intervening $j-i\le m$ steps is unchanged.

**Proof, from words to cells.** Within a segment every adjacent pair of steps shares an interior block of width at most $B$. Any product-preserving change of that pair is legal by redrawing just the shared block. In particular we have the two classical Hurwitz moves

$$
(x,y)\longmapsto(xyx^{-1},x),\qquad
(x,y)\longmapsto(y,y^{-1}xy).
$$

Let $W$ be a consecutive string with product $P$. Sliding it one place right across a letter $z$ gives

$$
W z\ \longmapsto\ (P z P^{-1}) W.
$$

Apply the first pair move starting at the right edge of $W$ and working leftward. The letters of $W$ stay in order and unchanged. Sliding left across a letter similarly gives $z W\mapsto W(P^{-1}zP)$ by the second pair move.

Choose any desired replacement $W\to W'$ with equal product $P$ and equal length $k\le m$. Some interval fits $k$ steps by taking a subinterval of one attaining $m$. Slide $W$ there, replace it by $W'$ in one move, then slide $W'$ back. The crossed letters are restored because the conjugations depend only on $P$. This works even if the original and chosen positions overlap. Each segment can be handled separately, proving the theorem.

These moves preserve reachability. A shortest path can still depend on where the roomy interval is. The pair moves are a tool for transport. The theorem allows **all** equal-product replacements of the specified length, which can give more connections than Hurwitz moves alone.

## A finite bound for every word length

For $k\ge 0$ write $S^k$ for the set of products of exactly $k$ steps, with $S^0=\{1\}$. Compute

$$
t=\min\{k\ge 0: |S^{k+1}|=|S^k|\}.
$$

The sizes are nondecreasing since right multiplication by a fixed step is injective, and they are bounded by $|G|$. At equality we have $S^{t+1}=xS^t=S^t x$ for every $x\in S$ by inclusion and equal size. Multiplying by further powers shows the same identities at every larger index.

**Bound.** Capacity $t+1$ suffices to connect all same-length words of any given product. This assertion about words holds for every nonempty $S$. The interval theorem transfers it to segments under conjugation stability.

To prove it, take a word with at least $t+1$ letters. For any desired initial letter $y$, the product $P$ of the first $t+1$ letters belongs to $yS^t$. Replace this prefix by $y$ followed by a realization of $y^{-1}P$ of length $t$. Match the target one letter at a time. Once the remaining suffix fits, its product agrees with that of the target suffix by cancellation, so replace it at once.

In the stable case we can express the terminal size through the subgroup

$$
H=\langle xy^{-1}: x,y\in S\rangle,\qquad h=|H|.
$$

This subgroup is normal in $\langle S\rangle$ since conjugation by a step permutes the generators. All steps have the same image in the quotient. Thus $S^k$ lies in one coset of $H$. At saturation $S^t x=S^t y$ for all $x,y\in S$, so $S^tH=S^t$ and the entire coset is present. If $|S|\ge2$, strict growth starting from $|S^1|=|S|$ gives

$$
t+1\le h-|S|+2.
$$

For a singleton $S$ every nonempty word class is already a singleton and $t=0$.

## The exact threshold from small graphs

Sometimes the bound is larger than necessary. The following finite test gives the least positive integer $M$ such that rewrites of length at most $M$ connect every set of equal-length, equal-product words, simultaneously for all lengths. We can compute it without listing the words.

For each $L=2,\ldots,t+1$ and each $P\in S^L$ form a graph on the feasible first letters

$$
X_{L,P}=\{x\in S:x^{-1}P\in S^{L-1}\}.
$$

Join distinct $x,y$ if some last letter $z\in S$ is possible with both. This means

$$
x^{-1}Pz^{-1}\in S^{L-2}
\qquad\text{and}\qquad
y^{-1}Pz^{-1}\in S^{L-2}.
$$

**Threshold theorem.** $M$ is the largest $L$ for which at least one of these graphs is disconnected, or $1$ if none is disconnected.

*Necessity.* A rewrite of length less than $L$ that changes the first letter leaves the last one in place. The first letter therefore cannot leave its graph component. Every vertex occurs as a first letter, so a disconnected graph forces $M\ge L$.

*Sufficiency.* For $L\ge t+2$ every graph is complete since $S^L=x S^{L-2} z$ for any $x,z\in S$ by saturation. Let $M$ be the proposed threshold. Induct on length. Words of length at most $M$ can be replaced directly. Otherwise the first-letter graph is connected. For an edge $x,y$ choose a common last letter $z$. Use induction on the suffix of length $L-1$ to realize a word beginning with $x$ and ending with $z$. Use induction on the prefix of length $L-1$ to realize a word beginning with $y$ and ending with that same $z$. Each use is legitimate by cancellation at the fixed end. Follow a path to the target first letter and finish by induction on the suffix. This proves the formula.

The threshold is universal over lengths and products. A particular segment can already be connected below it. In a row, capacities must also be physically realizable. In particular a segment of at least two steps always has capacity at least two.

### Examples and sharpness

* **Any swap of two of three objects.** In the permutation group $S_3$, the three transpositions form $S$. Two swaps give the three even permutations, so $t=1$. The threshold is two since distinct repeated swaps give the same product and one-step replacements change nothing.
* **Any nonidentity permutation of three objects.** Here $|S|=5$, $S^2=S_3$ and $t=2$. At $L=3$ every first letter is possible. Each first letter $x$ excludes at most one last letter $z=x^{-1}P$, which would force the middle step to be the identity. Two first letters always have an allowed last letter in common. Thus the threshold is two, strictly below $t+1=3$.
* **Walking around a circle.** In the additive group of integers modulo $q\ge3$, take $S=\{+1,-1\}$ and $r=q/\gcd(2,q)$. The sums $-k+2j$ for $0\le j\le k$ give $|S^k|=\min(k+1,r)$, so $t+1=r=h-|S|+2$. Two length-$r$ words, all forward and all backward, have equal endpoint. A shorter replacement keeps the number of forward steps unchanged since its change must be a multiple of $r$. Thus $M=r$ and both bounds are sharp.
* **Sharpness with noncommuting steps.** Take the direct product of this circle with any finite nonabelian group $K$ and all steps $(\pm1,g)$ with $g\in K$. Conjugation preserves the step set. For $k\ge1$ there are $|K|\min(k+1,r)$ products. Again $t+1=r$. Projecting onto the circle gives the same obstruction for words whose second coordinates are all the identity. Hence $M=t+1$ even with noncommuting steps.

## Counterexample without stability

Work in $S_4$ with steps $a=(3\ 4)$ and $b=(1\ 2\ 3)$. The conjugate $aba^{-1}=(1\ 2\ 4)$ is missing. Fix the left color to the identity and the right color to $ab$. Exactly two four-step words work, $aaab$ and $abaa$. This can be checked by multiplying the 16 words, as in the script below.

Their block colors are $(1,a,1,a,ab)$ and $(1,a,ab,aba,ab)$. They differ exactly in the third and fourth blocks. Use $B=2$.

| Block widths | Capacity | Width of the two changed blocks | Component sizes |
| --- | --- | --- | --- |
| $(1,1,1,2,1)$ | 3 | 3 | 1 and 1 |
| $(1,2,1,1,1)$ | 3 | 2 | 2 |

The same three-step replacement $aab\to baa$ is available in the abstract word graph in both cases. Only the second row can perform it. With just two legal rows in each layout there is no intermediate state. This disproves the unrestricted interval theorem. It does not say every unstable step set fails.

## Verification and context

The [historical comparison](ROW_PRIOR_ART.md#ordered-products-and-the-finite-test) derives the threshold from earlier general results on directed paths and products of subsets. The first-letter test compresses that calculation.

Run the following with Python 3.10 or later from the repository root.

~~~sh
python -B problems/constraint-geometry/check_products.py
~~~

[The script](check_products.py) enumerates legal words, expands them into cell rows and compares two partitions as sets of sets. One computes each actual edge by measuring the span of the differing cells using [the literal move check](check_colors.py). The other generates every same-product replacement up to capacity, anywhere in each segment. The two checks share the enumeration of states. Fixing the left endpoint to the identity loses no cases by left multiplication.

| Steps | Layouts | Rows before repeating budgets | Nonempty endpoint and budget cases | Components summed over cases |
| --- | --- | ---: | ---: | ---: |
| Three transpositions of $S_3$ | All copy patterns on 1–6 cells | 1,365 | 921 | 1,113 |
| Five nonidentity elements of $S_3$ | Same | 9,331 | 1,751 | 2,473 |
| Six transpositions of $S_4$ | Both six-cell layouts above | 2,592 | 144 | 264 |

All budgets from one to the number of cells were included. All partitions agreed. The script also verified the unstable counterexample separately.

[A separate threshold check](check_threshold.py) covers all 63 nonempty sets of steps in $S_3$, including sets that fail conjugation stability. It compares the small graphs with actual word rewrites for lengths 2 through $t+2$, giving 960 product and length cases. The numbers of alphabets with least universal length 1, 2, 3 and 4 are respectively 6, 24, 27 and 6. This checks the word theorem. The passage back to physical cells uses the extra stability hypothesis above. No Lean verification is claimed here.

The conjugating swaps and the ability to shift a letter are classical. See Huang, Lewis and Reiner, [*Absolute order in general linear groups*, Definition 2.6 and Remark 2.7](https://www-users.cse.umn.edu/~reiner/Papers/absgl_journal.pdf#page=4). In the commutative setting, degree bounds for connecting factorizations are closely related to [García Barroso, García-Marco and Márquez-Corbella, *Factorizations of the same length in abelian monoids*, §4](https://arxiv.org/pdf/2007.05567#page=12). Here we keep the order of factors, test a common last letter, and prove separately why a single physical interval can realize the abstract replacements. These comparisons leave the priority of the precise statements open.
