# Which matchings can reach each other?

*Written proof on 13 December 2026. [Lean formalization](Reachability.lean) on 14 December 2026. The classification covers one prescribed odd diagonal. Historical priority is unresolved.*

On a 6 × 6 board, mark positions **1, 2, 3** on the five-dot diagonal just below the main diagonal. All 64 matchings can reach each other by changing two or three pairs at a time. Move the last mark to **5** and there are still 64 matchings, now split into two groups of 28 and 36. Counting matchings misses this difference.

The rule has two parts. First put the directions in a standard form by small moves. An isolated pair of consecutive marks sometimes has to keep its direction choice. A third consecutive mark always supplies a way around that obstruction. Then look at the positions available to the single mark coming from the far side. It can cross one missing position. **Two consecutive missing positions on the standard route separate the groups.**

The proof gives both a test for impossibility and a sequence of moves whenever a connection exists. Open the [interactive examples](flip_examples.html) locally to see a detour on a 6 × 6 board and a blocked exchange on an 8 × 8 board.

## What stays fixed

Use the grid of [OEIS A403080](https://oeis.org/A403080). Pair all the vertices of a square of side $w=2n$ with $n\ge1$. Allow single steps right, down or diagonally down and right, read in either direction. A horizontal or vertical pair **marks both endpoints**. A diagonal pair lies along a line $D_d$ of constant column minus row $d$. Number positions on each line from 1 at its northwest end.

Choose one odd-length line $X=D_d$ and prescribe all its marks at

$$
1\le t_1<\cdots<t_m\le w-|d|,\qquad m\text{ odd},\qquad t_i\equiv i\pmod 2.
$$

Every other odd-length line has exactly one mark whose position is free. These conditions hold after every move. Marks on even-length lines are determined by the pairs. A **short flip** takes an alternating cycle of length four or six and replaces the matched edges by the other edges of the cycle. Thus two or three old pairs disappear. Conversely, losing two or three old pairs between perfect matchings gives exactly one short flip, since their symmetric difference consists of disjoint even cycles of length at least four.

### Two examples with changing directions

Take $X=D_{-1}$ in both examples. One neighboring even line $E$ has an odd number of connections to $X$. Read the prescribed marks in order. Write **1** for a mark going to $E$ and **0** for a mark going to the other side. This word is the **route**. One further pair reaches $E$ from the opposite odd line. Its position on $E$ is the **attachment** $y$.

* **A detour works.** On the 6 × 6 board with marks 1, 2, 3, $E$ is the main diagonal. Route 010 allows only positions 1, 4, 6. At that fixed route, 1 is separated from 4. Each arrow below changes exactly three pairs, leaving all other parts of the board alone.

$$
(010,1)\ \longrightarrow\ (001,1)\ \longrightarrow\ (001,3)\ \longrightarrow\ (010,4).
$$

* **A detour is impossible.** On the 8 × 8 board with marks 1, 4, 5, $E=D_{-2}$ has length six. Compare $(001,6)$ and $(010,6)$. Both send exactly one of the adjacent marks toward $E$. Exchanging them directly loses four pairs. The first state cannot move its attachment away to make the exchange easier. The proof below rules out even a simultaneous change. These boards belong to different components of sizes 48 and 288. The remaining component has 240 boards.

## The rule

Here and below, a **run** is a maximal group of consecutive marked positions on $X$. For example, 1, 4, 5 consists of a singleton and a run of two. All comparisons use the same board, prescribed line and positions.

1. Find $E$. It is $D_{d+1}$ if $w+d\equiv1\pmod4$ and $D_{d-1}$ otherwise. Put $\delta=0$ if $E$ is longer than $X$, and $\delta=1$ if shorter. Write $a_i=t_i-\delta$.
2. Read the route $b_1,\ldots,b_m$ and attachment $y$. Record $s_i$, the parity of the number of 1s through mark $i$. Thus $s_0=0$, $s_i=s_{i-1}\mathbin{\mathrm{xor}} b_i$ and $s_m=1$.
3. Form a standard list $c$ from $s$ using the following table, with all tests made on the original list. An index $1\le i<m$ is **internal** if $t_{i+1}=t_i+1$.

| Index | Value of $c_i$ |
| --- | --- |
| Endpoints $0,m$ and every index between runs | $s_i$ |
| Internal index satisfying the exception below | $s_i$ |
| Every other internal index | $a_i\bmod 2$ |

**Exception.** The two marks at indices $i,i+1$ form a whole run of exactly two. The surrounding parities are $s_{i-1}=1-\delta$ and $s_{i+1}=\delta$. In addition, either $i$ is odd and $y\le a_i$, or $i$ is even and $y\ge a_i+2$. All three conditions are required. Here $i$ counts marks from the beginning of the entire list.

4. The standard route has a 1 at $i$ exactly when $c_{i-1}\ne c_i$. List in increasing order the positions $1\le z\le |E|$ satisfying

$$
z+c_{k(z)}\text{ is odd},\qquad k(z)=\#\{i:a_i<z\}.
$$

Break the list wherever consecutive entries differ by at least three. Keep the piece containing $y$.

**Reachability theorem.** Two complete matchings can reach each other by short flips preserving the prescription **if and only if their standard routes agree and their attachments lie in the same piece of that route's list**. This includes paths that change the route and attachment at the same step.

**Fast version.** There is no need to list every position. Keep the standard route and the largest $q=a_j$ satisfying

$$
1\le q,\qquad q+1<y,\qquad c_{j-1}\ne c_j,\qquad q+c_{j-1}\equiv0\pmod2.
$$

Use zero when the set is empty. This number identifies the last pair of consecutive forbidden positions below $y$ by its first position. Indeed the parity test can fail at both $q$ and $q+1$ only if the prefix changes there, which requires a start $a_j=q$ and $c_{j-1}\ne c_j$. The final congruence tests the first failure. So equality of these two labels takes linear time in $m$ once the local data are read.

### Applying the test by hand

For the 6 × 6 example, route 010 gives $s=(0,0,1,1)$. The three marks form one run. Its two internal entries become 1 and 0, so $c=(0,1,0,1)$ and the standard route is 111. Its allowed list is $1,2,3,4,6$, all one piece. The same standard route works for every matching in this example.

For the 8 × 8 example, $\delta=1$, the starts are $0,3,4$, and $i=2$ is the only internal index. At $y=6$ the exception applies to both routes. Here is the complete calculation.

| Route | $s=c$ | Legal positions on the standard route | Label at 6 |
| --- | --- | --- | --- |
| 001 | $(0,0,0,1)$ | $1,3$ and then $6$ | $(001,4)$ |
| 010 | $(0,0,1,1)$ | $1,3,4,6$ | $(010,0)$ |

In the first row both 4 and 5 are unavailable. In the second row the attachment can visit 4. At attachment 1 or 3 the exception no longer applies and the two routes can reach each other. Thus even the number sent to each side in each run, together with the exact current attachment, can miss a separation.

**Sensitivity check.** Omitting the two-mark exception in a temporary version of the test incorrectly assigns both states at 6 the label $(010,0)$. Comparing this simplified rule with the actual edge graphs on increasing even boards first revealed a false connection at side 8, for precisely this pair.

The second part of the label matters independently. On the [10 × 10 example](ATTACHMENTS.md) with marks 1, 4, 7 the standard route 010 has pieces $1,3$ and $6,8,10$. Positions 3 and 6 have the same standard route and different labels.

## Proof

We first describe the coordinates of a matching. We then prove that no move can change its label. Finally we construct a path for every pair with equal labels.

### 1. Local coordinates

Across a cut between successive lines, the number of crossing pairs has the parity of the number of vertices on one side, since internal pairs cover two vertices. Starting at $D_{1-w}$, the line lengths alternate odd, even, odd, even. The parity of the cut count therefore repeats odd, odd, even, even. This gives the formula for $E$ above and pairs up successive odd lines around the even lines of offsets $2-w,6-w,\ldots,w-2$.

Write $F$ for the other even neighbor of $X$, allowing the empty line at the boundary. Call the odd neighbor of $E$ opposite $X$ the line $Y$. Every odd line other than $X$ sends its only mark across its odd cut. In particular $Y$ sends its mark to $E$, giving $y$, and no other line sends marks to $F$. The number sent from $X$ to $E$ is odd. Every other pair of odd lines and its shared even line forms an independent ordinary block. All remaining lines without marks pair internally.

On any line the unmarked runs must be even and then fill uniquely. Equivalently the marked positions, in order, have the parities of their ranks and their total number has the parity of the line length. A prescribed mark $i$ has candidates $a_i,a_i+1$ on $E$ or $f_i,f_i+1$ on $F$, where $f_i=t_i-1+\delta$. Discard positions outside the line. Candidates occur in source order. On $E$, a selected source lands before the reserved position $y$ exactly when $a_i<y$. Thus the necessary and sufficient condition on an odd route and an in-range attachment is

$$
y+s_{k(y)}\text{ is odd}. \tag{1}
$$

Indeed, this tests the rank of $y$. Insert $y$ in the indicated order and choose every other target by its rank parity. Consecutive ranks have opposite parity, excluding a tie between neighboring candidates or with $y$. A possible target zero occurs only for a first source on a shorter line. It must use 1 by odd first rank. A possible target just beyond the end occurs only for a last source on a shorter line. Its final rank is even and excludes that odd target. On $F$ the same argument applies with no insertion. The unique odd-positioned neighbor of $y$ on $Y$ is $y$ for odd $y$, and $y-1$ or $y+1$ for even $y$ according as $Y$ is shorter or longer than $E$. This proves uniqueness and existence in the affected lines. See also the [switch correspondence](SWITCHES.md#geometry-of-the-extra-attachment).

If $k(y)=i$ is internal, then $y=a_i+1$. Equation (1) forces $s_i=a_i\bmod2$. We will call this entry **pinned**. In particular the original $y$ is always legal for $c$, since normalization leaves its tested entry unchanged.

### 2. Two limits on every short flip

**Across a gap.** The total number of direction changes is even, since the route has odd weight at both ends. If $s_i$ changes, some mark on each side of $i$ changes direction. Their vertices on $X$ are separated by $(g,g)$ in coordinates with $g\ge t_{i+1}-t_i$. Each of the two arcs between them in the cycle has length at least $g+1$. Length $g$ would require using only diagonal steps, but both edges at either changed mark go off $X$. Between runs the gap is odd and at least three, so the cycle would need at least eight edges. Thus every entry between runs is invariant. This is the [gap bound](SHORT_FLIPS.md#why-the-gap-matters).

**Along the attachment line.** If $y$ changes to $z$ with $z-y\ge3$, their neighbors on $Y$ differ by at least two positions. The two crossing edges are the only edges connecting $Y$ to other lines in the union of the matchings. The cycle must use both, at least two steps along $Y$, and at least three steps between the two positions on $E$ by coordinate distance. This is at least seven steps. Reversing the flip gives the other direction, so every short flip has $|z-y|\le2$, even if directions also change.

### 3. The exact cost of changing one internal entry

Fix $y$ and an internal index $i$. Toggling $s_i$ alone reverses $b_i,b_{i+1}$. It is legal as a matching whenever the entry is not pinned, by (1). Here we ask when it is a *single short flip*. Write

$$
q=a_i,\qquad p=s_{i-1},\qquad e=\mathbf 1_{\{y\le q\}}.
$$

Since $y\ne q+1$, the reserved position comes before both sources in target order or after both. All other sources keep their rank parity and targets. We hold the other blocks fixed.

* **00 versus 11.** On one side two targets are inserted and on the other two are removed. Consecutive starts and opposite rank parities give consecutive targets. In the absence of those two targets the same vertices form a diagonal pair. Indeed the first has the parity of the next rank after the preceding target, which is the starting parity of the free run. The move loses two crossing pairs and one diagonal pair. It is a six-cycle flip.
* **01 versus 10.** Each side has one target in question. On $E$ it is chosen from $q,q+1$ in one matching and $q+1,q+2$ in the other. Its rank has parity $p+1+e$. Hence it either stays at $q+1$ or moves two positions, the latter exactly when $p+1+e\equiv q\pmod2$. On $F$ the corresponding start is $f_i$ and the rank has parity $i-p$, since among the first $i-1$ marks the number sent to $E$ has parity $p$. The target on $F$ moves two positions precisely when $i-p\equiv f_i\pmod2$. For each two-position move the middle vertex is free of other targets by the common order in both matchings. The diagonal pair covering it switches from one side to the other. This costs one additional old pair on that line.

The second case loses two crossing pairs plus zero, one or two diagonal pairs. Only two jumps together block a short flip. Using $t_i\equiv i\pmod2$ and the fact that the two directions are opposite precisely when $s_{i+1}\ne p$, the conditions for four lost pairs simplify to

$$
s_{i-1}=1-\delta,\qquad s_{i+1}=\delta,\qquad i\equiv e\pmod2. \tag{2}
$$

Call this an **obstruction to a single toggle** at an unpinned index. The last equality means that $i$ is odd with $y\le q$, or $i$ is even with $y\ge q+2$.

One useful strengthening follows from (1). In the odd case $y=q$ would test $q+s_{i-1}$, which is even. In the even case $y=q+2$ would test $q+2+s_{i+1}$, also even. Thus (2) puts $y$ at most at $q-1$ in the odd case and at least at $q+3$ in the even case. Out-of-range positions are excluded anyway.

### 4. Why a run of two can keep a permanent choice

We prove that **every short flip preserves $c$**. Between runs this follows from step 2. For internal indices in runs of length at least three the prescribed value of $c_i$ is constant. Consider a run of exactly two with internal index $i$. Both surrounding entries $s_{i-1},s_{i+1}$ are fixed by step 2 or are endpoints.

By reversibility it suffices to start at a state with $c_i\ne q\bmod2$ and show that this value persists. Here the exception applies, (2) holds and $s_i=c_i$.

If $s_i$ changes, both directions of this run must reverse. No other direction can change, since at most three old pairs are lost and the total number of changed directions is even. With $y$ fixed, step 3 requires four losses. If $y$ also changes, the two-position jump on $F$ is still forced because the rank there is independent of $y$. We lose the two old crossings from $X$, a diagonal pair on $F$ and the old crossing from $Y$. Again this is at least four. Thus $s_i$ stays put even in a simultaneous move.

Now $q+1$ remains forbidden because it would pin $s_i$ to the other value. In the odd case $q$ is forbidden too, so a move from $y\le q-1$ to the other side would have to reach at least $q+2$. In the even case $q+2$ is forbidden too, so a move from $y\ge q+3$ would have to reach at most $q$. Both contradict the two-step limit. The exception therefore persists, proving invariance of $c_i$.

The standard route is consequently identical all along a path. Every attachment along that path is legal for this same route by step 1, and successive attachments differ by at most two. They remain in one piece. This proves necessity, including flips that change several coordinates at once.

### 5. How a third mark removes a temporary obstruction

Keep $y$ fixed. For each index where the current $s_i$ differs from $c_i$, the index is internal and unpinned. If (2) fails, toggle it by step 3. If (2) holds, this cannot be a run of two, since its surrounding entries are fixed and the exception would have kept $s_i$. The run therefore has at least three marks.

Choose a neighboring internal index $j=i-1$ or $i+1$ in the same run. Its start is $q-1$ or $q+1$. The strengthened bounds at the end of step 3 ensure that $j$ is unpinned and lies on the same side of $y$ as $i$. Its value of $e$ is the same but its index parity is opposite. Hence (2) fails at $j$ regardless of its surrounding entries. Perform three toggles in order

$$
j,\quad i,\quad j.
$$

The first changes one of the two surrounding parities that caused (2) at $i$. The second sets $s_i$ to its desired value. The last restores the helper. Each toggle is a single short flip. No other entry has changed in the result. Continuing gives the standard route in at most three short flips per internal index, without moving $y$.

### 6. Finishing the path

Normalize both endpoints by step 5. If their labels agree, they now have the same route and their attachments are in the same piece. Walk between them through consecutive legal positions. The [fixed-route argument](ATTACHMENTS.md) gives a short flip at each step, as follows. Call a start selected if its mark goes to $E$.

* From $y$ to $y+1$, (1) requires a selected start at $y$. That source exchanges its target with the attachment. The mark on $Y$ stays put or moves two positions. This loses two crossings and at most one diagonal pair.
* From $y$ to $y+2$ with $y+1$ forbidden, (1) rules out selected starts at both $y$ and $y+1$. The targets from $X$ stay fixed. On $E$ the diagonal pair at $y+1,y+2$ moves to $y,y+1$. The mark on $Y$ moves two positions. One crossing and two diagonal pairs change.

The reverse steps are available as well. By uniqueness in step 1, the affected lines now agree with the normalized destination.

Each ordinary block is connected independently. Its even line receives two targets $u<v$ with $u$ odd, $v$ even, in either assignment to the neighboring odd lines. Move $u$ down by twos to 1, then $v$ down by twos to 2. Each step changes one crossing and one diagonal pair on each of the two affected lines. At 1 and 2, exchange the assignment if needed. A shorter neighbor keeps its mark at 1 and a longer neighbor moves between 1 and 3. At most one neighbor is longer, so the exchange loses two or three pairs. Reversing such moves reaches any desired assignment.

Finally reverse the normalization of the destination. This gives a path of complete matchings, proving sufficiency and the theorem. For $r$ runs, at most $6(m-r)+|E|-1$ flips are needed on the prescribed block. The ordinary blocks contribute at most a quadratic number in the side length in total. These bounds concern the constructed path. Shorter paths can exist.

## Exactly when the entire graph is connected

With **two or more runs**, the graph is disconnected. In fact the direction parity of each run is fixed by step 2, and every choice of run parities with odd total occurs. Choose a route with those parities. For a longer $E$ use $y=1$. For a shorter $E$ take the first positive position on $X$ that is unmarked or points to $F$. The gap between two runs guarantees that this position is at most $|E|$. Exactly $y-1$ selected starts are below $y$, so (1) holds. Thus $r\ge2$ runs give at least $2^{r-1}$ components.

If all the marks form one run of length at least three, **every matching in the prescription can reach every other one**. All internal entries of $c$ are fixed by their starts. Every consecutive pair of forbidden positions would have to begin at a start $a_j$. For $j<m$, position $a_j+1$ is legal by its internal entry $c_j$. For $j=m$, position $a_m=a_{m-1}+1$ is legal by $c_{m-1}$. Hence no break exists.

With **one mark**, the only route is 1. Positions up to $a_1$ must be odd and positions above it must be even.

* For a longer $E$ the start $a_1$ is odd, so the lists meet at consecutive positions and the graph is connected.
* For a shorter $E$ the start is even. At either end of $X$ one of the two lists is empty and the graph is connected. At an interior mark there are exactly two components, separated by the forbidden positions $a_1,a_1+1$. On the 8 × 8 board at $D_{-1}$, prescribing just position 3 gives legal positions $1,4,6$.

## What Lean proves

The theorem [`A403080.Reach.complete_reachability`](Reachability.lean) compares **two whole perfect matchings**. It quantifies over every admissible list of odd length, including a single mark, on every odd line of every even square. Each intermediate board belongs to the same prescribed family. The theorem allows simultaneous direction and attachment changes.

The statement in Lean is

```lean
theorem complete_reachability (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1)
    (hv : Admissible (width n (2*i+1)) xs) (a b : Eligible n i xs) :
    Connected a b ↔ label i xs a.val = label i xs b.val
```

Here the board side is $2n$. Lean stores shifted diagonal indices. Its index $2i+1$ corresponds to the offset $2i+1-2n$ used above. For example, on the 6 × 6 board the offset $-1$ corresponds to $i=2$. The number $h$ counts pairs of marks beyond the first.

| Part of the argument | What the kernel checks |
| --- | --- |
| [Moves](ReachCycleBase.lean) and [equivalence](Reachability.lean) | A move replaces exactly one alternating cycle of four or six distinct edges. [Vertex incidence](ReachDegree.lean) and the [short-cycle proof](ReachCycle.lean) establish the equivalent test using at most six edges in the symmetric difference of distinct boards. |
| [Coordinates](ReachCoordinates.lean) and [actual edges](ReachMatch.lean) | Every legal local state can be realized and determines its placement uniquely. The [crossing](ReachCrossChanges.lean) and [diagonal](ReachDiagonal.lean) proofs account for every removed or added edge exactly once. |
| [Necessity](ReachUpper.lean) | Every short move satisfies the gap, jump and isolated-pair restrictions. [Normalization](ReachNormal.lean) shows that the label survives all such moves. |
| [Sufficiency](ReachLower.lean) | The normalization toggles and attachment steps respect the edge budget. The [ordinary blocks](ReachProduct.lean) are connected. [Lifting](ReachLift.lean) realizes the entire path on actual matchings. |
| [Finite test](ReachFinite.lean) | Equality of the computed keys is equivalent to the mathematical rule. [`canReach_correct`](Reachability.lean) proves the Boolean answer correct for every eligible pair. |
| [Statement check](ReviewReachability.lean) | A separate specification reads the original crossing and diagonal lists, defines a walk by appending legal steps, and recomputes the parity and break tests. It checks the statement of the same proof. |
| [Illustrated boards](ReachExamples.lean) | Lean verifies the six full matchings, their prescriptions, routes and attachments. It checks all three 6 × 6 moves and proves that no legal path joins the two 8 × 8 boards. |

The first entry of the Lean key records the standard prefix through **every physical position** on $X$. At an unmarked position it repeats the preceding value. At a marked position the change from the preceding value gives the standard direction bit. The second entry is the last forbidden pair below the attachment, as in the fast version. The Python implementation stores just the direction bits and uses a shorter scan. Lean proves the mathematical criterion and its own decision procedure. The Python path generator, running-time bound, and separate corollary about when the whole graph is connected remain outside this formalization.

The reviewer file also checks the 10 × 10 example at the level of its local data. Attachments 3 and 6 give identical standard prefixes, with last forbidden pair indicators 0 and 4 respectively. As a sensitivity check in a separate session, Lean rejected the deliberately reversed claim that the two 8 × 8 labels agree.

## Reproduction and limits

Run these from the repository root with Python 3.10 or newer. The first command also needs Lean 4.36.0. See the [build instructions](README.md#lean-boundary) for the compiler path option and the axiom checks.

```sh
python -B problems/a403080/check_lean.py
python -B problems/a403080/verify_reachability.py
python -B problems/a403080/verify_reachability.py --extended
```

- **Whole boards.** [The grid enumerator](verify_short_flips.py) builds the matchings from vertex choices and the graph from simple four- and six-cycles. The reference search does not use the direction criterion to accept or reject a move. The test covers all admissible prescriptions on sides 2, 4, 6 and 8, plus the 10 × 10 example. The 101 prescriptions give 92,164 matching instances across 153 components, counting each prescription separately. Reflections are included. Every board is decoded, rebuilt exactly, and assigned a label. Each graph component has a unique label and each label occurs in a single component. One constructed path per component is checked against enumerated boards, along with the three illustrated flips.
- **Local strips.** [The second comparison](verify_reachability.py) uses [direct grid matching on the local lines](verify_prior_art.py), appends the far line by its unique neighbor rule and compares actual edge differences for every pair of fillings. It shares that far-line observation with the proof. It includes both lengths of the far neighbor where possible, even testing some local geometries that need not be active on an even square. The default covers prescribed line lengths through 9. The extended run through 11 covers 695 local cases, 153,742 states, 119,453,401 comparisons and 1,966 components. Paths from every state to a representative passed 1,425,926 individual move checks. This finite evidence is separate from the all-sizes argument.
- **Using the result.** [Strip.label and Strip.path](reachability.py) take a direction tuple and a one-based attachment. [Problem](flip_boards.py) accepts whole matchings, verifies the prescription and builds a path or returns `None`. Each pair is a tuple of four zero-based coordinates in row, column, row, column order. Output edges use the earlier endpoint first. The path constructor favors a uniform proof over shortest paths.

For example, from this folder in Python one can reconstruct complete boards and check each step.

```python
from flip_boards import Problem

p = Problem(6, -1, (1, 2, 3))
outside = {d: (1, 2) for d in p.ordinary}
a = p.build(((0, 1, 0), 1), outside)
b = p.build(((0, 1, 0), 4), outside)
assert p.label(a) == p.label(b) == ((1, 1, 1), 0)
path = list(p.path(a, b))
assert path[0] == a and path[-1] == b
assert all(len(u ^ v) in (4, 6) for u, v in zip(path, path[1:]))
```

### Relation to previous work

This is a follow-up to the [short-flip obstruction](SHORT_FLIPS.md) and the [fixed-route proof](ATTACHMENTS.md). The [Lean switch proof](Switches.lean) supplies the underlying correspondence. The classification uses the same original grid model.

The targeted literature check on 13 December 2026 covered triangular-lattice dimer dynamics, parity around holes, constrained flips, and perfect matching reconfiguration by short alternating cycles. [Hartarsky, Lichev and Toninelli, Theorem 8](https://ems.press/content/serial-article-files/48377#page=7) connect the unrestricted grid with four- and six-cycles. The split of 28 and 36 shows why restricting all intermediate states creates a different problem. [Bonamy et al.](https://arxiv.org/abs/1904.06184) study reconfiguration with four-cycles. [Bošković](https://arxiv.org/abs/2607.16101) studies cycle length bounds on decorated graphs. Neither comparison identifies this criterion for a movable attachment and prescribed marks. The [broader source review](PRIOR_ART.md) records the search limitations. An equivalent statement in different coordinates remains possible.

The [extended review on 15 December](REACHABILITY_PRIOR_ART.md) found direct precedents for the eight-edge butterfly and for studying how smaller moves can replace it. The review located no equivalent complete criterion for this prescription. The [edge tests](EDGE_TESTS.md) give a written corollary and two examples showing why fixed additive scores alone cannot classify the components.

The [four-counter formula](COMPONENT_COUNT.md) gives the number of groups without iterating over routes. A separate [sum of powers of two](COMPONENT_COUNT.md#counting-the-members-of-one-group) counts the boards in an individual group. Moving the middle mark in the 12 × 12 example doubles the smallest group while the number of groups remains five.
