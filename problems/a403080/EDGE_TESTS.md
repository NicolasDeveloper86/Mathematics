# What can a sum of edge weights tell us about reachability?

*15 December 2026. Written consequences of the [reachability theorem](REACHABILITY.md) and two finite certificates. [Direct checks](verify_reachability_prior_art.py) passed. These additional arguments are outside the Lean proof. [Historical comparison](REACHABILITY_PRIOR_ART.md).*

On the 8 × 8 board, prescribe positions **1, 4, 5** on the line just below the main diagonal. Imagine giving every possible pair its own score. Require that every legal move preserve the sum of the scores. **There are two unreachable boards that must tie, however you choose the scores.** Even using every such score together misses the separation.

There is a way around this. First ask which groups of consecutive marks send an odd number of marks toward the active neighbor. The answers tell us **which individual pairs to look at**. In the example, once we know that mark 1 goes to the other side, we can check whether mark 5 pairs with position 5 on the active neighbor. With the opposite direction at mark 1, this same pair can change during a legal move.

## A comparison that rules out every fixed additive score

Use the [original prescription and move rule](REACHABILITY.md#what-stays-fixed) throughout. A component consists of all boards reachable from a given board. Let $M(b,y)$ be a matching with direction word $b$ and attachment $y$, using identical choices on all unrelated blocks. In the formulas below, write $[b,y]$ for the vector with one coordinate per possible board edge, 1 if that pair occurs and 0 otherwise.

On the 8 × 8 example, fix the same unrelated blocks throughout. Put $D(b,c;y)=[b,y]-[c,y]$. Directly comparing edges gives the integer identity

$$
D(001,010;6)=D(001,010;1)+D(100,111;2)+D(111,100;6).
$$

The two boards on the left are in components of sizes 48 and 288. Each difference on the right is a **single legal six-edge move**. These three moves are available in different places in the graph. Their sum is an identity of edge counts. They cannot be executed as a path between the boards on the left.

Assign any fixed weights to edges, with values in any abelian group, and sum the weights of the edges in a matching. If every allowed move preserves this sum, each term on the right contributes zero after weighting. So the difference on the left also contributes zero. This covers ordinary sums, parity tests on any subset of edges, and any collection of such invariants. It says nothing about weights selected **after** observing a conserved quantity.

A second example tests the gap in the attachment list. On the 10 × 10 board prescribe **1, 4, 7** on the same offset. Put $D_b(y,z)=[b,y]-[b,z]$. Then

$$
D_{010}(3,6)=D_{001}(3,5)+D_{111}(5,4)+D_{100}(4,6).
$$

Again all three right-hand terms are legal six-edge moves. On the left each attachment can move locally, but $1,3$ and $6,8,10$ are separate pieces of the same standard route. The two examples cover different reasons for disconnection.

## A two-stage rule using actual pairs

This is an equivalent way to read the [complete criterion](REACHABILITY.md#the-rule). It only inspects the partners of prescribed marks. The attachment itself need never be read.

Write $X_i$ for the **mark of rank $i$** at position $t_i$ on the prescribed line. Write $E_j$ for position $j$ on the active even neighbor, the side receiving an odd number from $X$. Set $\delta=1$ if $E$ is shorter than the prescribed line and 0 otherwise. A run is a maximal group of consecutive marks.

1. For each run record the parity of the number of its marks paired toward $E$. If these records differ, the boards are separated.
2. For each run starting at rank $i$, put $q=t_i-\delta$. Write $p$ and $r$ for the cumulative parities immediately before and after the whole run. The first stage already determined both. Inspect the following pairs, treating any out-of-range pair as absent.

| Length of run | Test only when | Record whether this edge occurs |
| --- | --- | --- |
| One | $p\ne r$ and $p\equiv q\pmod 2$ | $X_i E_q$ |
| Two | $p=1-\delta$, $r=\delta$, $i$ odd | $X_i E_q$ |
| Two | $p=1-\delta$, $r=\delta$, $i$ even | $X_{i+1} E_{q+2}$ |

**The boards communicate exactly when all the recorded values agree.** The first stage always uses the same tests. In the second stage the parity results select the edges. This dependence is essential in view of the signed identities above.

### Proof

Use the standard prefix $c$ and the actual prefix $s$ from the theorem. Run parities determine all entries between runs and at both ends. Inside a run every entry is standard by default, with $c_i\equiv q\pmod2$ at its first internal index. The only possible departure from the default is in a run of two with the surrounding parities in the table.

In such a double run precisely one mark goes to $E$.

* For odd $i$, $p\equiv q$. A nondefault entry requires $s_i\ne p$ and $y\le q$. Thus the first mark goes to $E$. Its target has rank parity $p+1+\mathbf 1_{\{y\le q\}}$ and is either $q$ or $q+1$. It lands at $q$ exactly in that exceptional case.
* For even $i$, $r\equiv q$. A nondefault entry requires $s_i=p$ and $y\ge q+2$. Thus the second mark goes to $E$. Its target has rank parity $p+1+\mathbf 1_{\{y\le q+1\}}$ and is either $q+1$ or $q+2$. It lands at $q+2$ exactly in that exceptional case.

Thus the first stage and the double-run tests recover $c$ in both directions. For a common $c$, it remains to detect the side of each pair of consecutive forbidden positions. Such a pair must start at some $a_j=t_j-\delta$ where $c$ changes. Indeed, at two successive positions with the same prefix the legality test alternates.

Every default internal entry makes $a_j+1=a_{j+1}$ legal, excluding a forbidden pair beginning at either start. This handles all runs of length at least two except a nondefault double. In that double the unique standard direction toward $E$ is at its first mark for odd $i$ and at its second for even $i$. The possible forbidden pair starts at $q$ or $q+1$ respectively. The exception has already put $y$ on a prescribed side of it, so it cannot distinguish two boards with equal $c$.

For a singleton at $q$ there is a break precisely when both $q,q+1$ are in range, $p\ne r$ and $p\equiv q$. The rank parity $p+1+\mathbf 1_{\{y\le q\}}$ puts the target at $q$ exactly on the lower side. If one of the two positions is out of range there is only one possible side and the test is constant. This proves that the singleton tests distinguish exactly the remaining pieces, completing the proof.

### An equivalent description by pairs that never move

For a component $C$ let $I(C)$ be the intersection of the edge sets of all its boards. **Any two different components have an edge present throughout one and absent throughout the other.** In particular $I(C)=I(C')$ if and only if $C=C'$.

For different second-stage answers the corresponding edge in the table works. For different first-stage answers, choose a boundary after mark $i$ where the cumulative parities disagree. Such a boundary exists because the final parity is always 1. On the other even neighbor $F$ let $f_i=t_i-1+\delta$ and $v=f_i+2$. All targets from the first $i$ marks on $F$ lie at or below $v-1$, all subsequent targets at or above $v+1$ because the next start is at least $f_i+3$. Thus $v$ is unmarked, and both adjacent positions exist. No other line sends a mark to $F$.

Among the first $v$ positions of $F$ the number left for diagonal pairs has parity $v-i+s_i$. Position $v$ pairs with $v-1$ exactly when this is even. Hence the presence of that edge determines the cumulative parity at this boundary and separates the components. This characterization uses equality of the two full intersections. The two-stage rule avoids computing the intersections.

## Reproduce the checks

From the repository root run

~~~sh
python -B problems/a403080/verify_reachability_prior_art.py
~~~

The [checker](verify_reachability_prior_art.py) uses the [grid enumerator](verify_short_flips.py) for both vertices and moves. It never calls the standard-route algorithm. It compares the two-stage answers in both directions with all 153 components from 101 prescriptions, covering 92,164 matching instances on all even boards through side 8 plus the 10 × 10 example. It also intersects and unions the actual edges in each component and checks the separating-edge claim for every pair of components within a prescription.

For each displayed local state the checker chooses the lexicographically first complete matching in the enumerated list of choices, comparing sorted edge lists. It verifies the two integer identities by comparing multiplicities after moving all negative terms to the other side. It also checks disconnection on the left, legal cycle lengths on the right, and the [butterfly and triangle comparisons](REACHABILITY_PRIOR_ART.md#the-same-eight-edges). These comparisons share the earlier full-grid enumerator. The general two-stage proof depends on the reachability theorem.

As a sensitivity check, discarding the second run's edge test merged the two 8 × 8 boards incorrectly. It also merged the two 10 × 10 boards incorrectly. In the first case the missed pair joins position 5 on the prescribed line to position 5 on the active neighbor. In the second it joins position 4 to position 4.
