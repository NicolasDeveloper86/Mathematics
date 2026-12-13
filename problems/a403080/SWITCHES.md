# Two reversible switches for each extra pair of marks

*13 December 2026. James Propp suggested looking for a free action by commuting involutions and pointed us to [Domino Tilings with Barriers](https://arxiv.org/abs/math/9801067), his paper with Richard Stanley. We thank him for the suggestion. Responsibility for this construction and proof rests with this project. The [Lean proof](Switches.lean) below treats the one-line grid problem. [Historical priority](SOURCES.md#the-switch-construction-and-earlier-bijections) is unresolved.*

## The idea

The [literature review](PRIOR_ART.md) found a [second derivation using line graphs](LINE_GRAPH.md) and a [comparison with ordinary short flips](SHORT_FLIPS.md). The older line-graph enumeration explains much of the construction once the attachment is fixed.

On the $6\times6$ board prescribe marks at positions $1,2,3$ of a five-vertex line. The 64 complete boards split into 16 families of four. Inside each family two switches can be set independently. Each switch undoes itself, and the order of the switches makes no difference. One switch controls the middle mark. The other records a choice at the ends or moves a neighboring attachment by one step.

There is a trap. The four raw choices for which marks go toward the center give 16, 12, 16 and 20 boards, ordered by the subsets $(1),(2),(3),(1,2,3)$. Those choices alone cannot be the two independent switches. The construction below changes the coordinates so every combination occurs exactly once in each family.

## Claim

Use [the earlier proof](previous/PENULTIMATE.md) for coordinates, cut parity and the unique filling outside the active even line. Fix an odd line $X$ of length $2r-1$ and admissible marks $T=(t_1,\ldots,t_{2h+1})$ on it. Each other odd line has exactly one mark at an unspecified position. Let $\mathcal M(T)$ denote the resulting matchings. Set $L=t_1$, $R=t_{2h+1}$. There is an explicit bijection

$$
\mathcal M(T)\ \longleftrightarrow\ \mathcal M((L))\times\{0,1\}^{2h}.
$$

For $h=0$ take the identity. For $h\ge1$, the map below uses no enumeration or ranking of the matchings. It changes only the neighborhood of $X$. In particular the number of families is exactly the single-mark count $M_n/r$. The factor $4^h$ follows from the switches.

## Geometry of the extra attachment

Let $E$ be the neighboring even line across the active cut of $X$, and $F$ the other even line. Write $\delta=0$ when $E$ is longer than $X$ and $\delta=1$ when it is shorter. Set $a_i=t_i-\delta$. For each mark write $b_i=1$ if it goes to $E$ and $0$ if it goes to $F$. The sum of the bits is odd by cut parity. There is one further attachment to $E$ from the odd line on the far side. Call its position on $E$ simply $y$.

For fixed legal $y$ on $E$ and an odd route $b$, there is exactly one local completion if

$$
y+\sum_{i:a_i<y}b_i \quad\text{is odd},
$$

and none otherwise. Here a local completion includes the free single mark on the far side and leaves the unrelated triples alone.

Indeed, each source going to $E$ can reach $a_i$ or $a_i+1$ within the line. It must land before $y$ precisely when $a_i<y$, since it cannot use $y$. If $j$ sources land before $y$, the attachment has rank $j+1$ and must have that parity. Conversely assign each source the target whose parity equals its rank after inserting $y$. The candidate intervals are ordered, and consecutive ranks have opposite parity, ruling out equal targets, including a tie with $y$. When $E$ is shorter, a source at position one precedes $y$ and must take target one. A source at the last position follows $y$ and has even final rank, excluding the out-of-bounds odd target. There is exactly one odd-positioned neighbor for $y$ on the far line. The even number of attachments to $F$ fill uniquely by the same ordering and parity argument. All remaining unmarked runs pair uniquely. This proves the criterion.

## Encode and decode

Let $\ell=L-\delta$ and $u=R-\delta$. For the single-mark pattern $(L)$ the sole mark goes to $E$. Its attachment $y_0$ must be odd when $y_0\le\ell$ and even when $y_0>\ell$.

Keep the $2h-1$ interior route bits $b_2,\ldots,b_{2h}$. The last bit $c$ and the single-mark attachment $y_0$ are as follows.

1. **Before or at the left boundary**, $y\le\ell$. Set $y_0=y$ and $c=b_1$. The attachment is odd. Decode with $b_1=c$ and choose the last bit to give odd total.
2. **Past the right boundary**, $y>u$. Set $y_0=y$ and $c=b_{2h+1}$. The attachment is even. Decode with that last bit fixed, choosing the first to give odd total.
3. **Between the boundaries**, $\ell<y\le u$. Pair the integers $\ell+1,\ldots,u$ consecutively from the left. They lie on $E$ and their number $R-L$ is even. Set $y_0$ to the even member of the pair containing $y$, and $c=0$ if $y=y_0$, otherwise $c=1$. Decode $y$ by this same pair. The first mark lies before the attachment in the starting-value order and the last does not. Thus the displayed parity condition determines $b_1$ uniquely from the interior bits. Odd total determines $b_{2h+1}$.

Each case preserves its region. The resulting $y_0$ always gives a valid single-mark completion. Every such completion with any bit word decodes in the same region, giving a valid matching, and both procedures reverse each other. This proves the bijection.

## The action

Flip one of the $2h$ encoded bits and decode, keeping the single-mark board fixed. For an interior mark this switches its direction together with the first mark if its starting value is below $y$, or the last mark otherwise. It keeps $y$ fixed. Flipping $c$ switches both endpoint directions outside the middle interval. Inside, it moves $y$ to its paired neighbor and restores the forced endpoint directions. The affected diagonal runs are then refilled. The number of changed edges need not be bounded independently of board size.

These involutions commute because they flip different coordinates. No nonempty subset fixes a matching because it changes its unique word. The orbits are precisely the fibers over single-mark boards. This identifies the quotient and gives the exact count, beyond divisibility alone.

## One family you can check

Return to the $6\times6$ example. Use the five-dot diagonal just below the main diagonal. Start with one particular board with only position 1 marked there. Choose one whose extra attachment from the far side meets the main diagonal at position 2. Keep the rest of the board outside the four affected diagonals fixed.

The two switches now give these four boards with marks $1,2,3$. A mark going toward the center connects to the main diagonal. The last column records where the mark from the opposite side connects to that same diagonal.

| Switches | Marks going toward the center | Extra attachment |
| --- | --- | ---: |
| 00 | 1 | 2 |
| 01 | 3 | 3 |
| 10 | 1, 2, 3 | 2 |
| 11 | 1, 2, 3 | 3 |

The last two boards send all three marks in the same directions. The attachment distinguishes them. This is why simply counting directions obscures the fourfold symmetry. [ReviewSwitches.lean](ReviewSwitches.lean) checks the four rows and the total of 64.

## What Lean proves

The main theorem is [`A403080.Switch.switch_bijection`](Switches.lean). It takes exactly the board size, a valid odd-line index, and an admissible list of $2h+1$ marked positions. Each other odd line has exactly one unspecified mark. Both sides use perfect matchings made of actual grid edges.

| Part of the argument | Formal check |
| --- | --- |
| Recover the local filling | [`active_spec`](SwitchGeometry.lean) and [`placement_chart`](SwitchPlacement.lean) show that the parity test is exact and the targets are unique. |
| Recover the directions and attachment | [`encode_ok` and `decode_ok`](SwitchBits.lean) prove the two inverse identities. [`interior_flip` and `last_flip`](SwitchInterior.lean) give the individual rules. |
| Recover the whole board | [`lift_routes`](SwitchBoards.lean) keeps the other blocks fixed. [`Pattern.unpack_pack` and `Pattern.pack_unpack`](Switches.lean) prove the identities on complete matchings and settings. `singleton_identity` covers $h=0$. |
| Operate the switches | [`Pattern.flip_twice`, `flip_comm`, `act_free` and `orbit_iff`](Switches.lean) prove reversibility, commutation, absence of fixed points for nonempty subsets, and exactly one single-mark board per family. |
| Bound what changes | [`Pattern.act_local`](Switches.lean) and the [edge lemmas](SwitchLocality.lean) confine all changes to four consecutive diagonals and the three cuts between them. This holds for any subset of switches at once. |
| Derive the count | `family_count` gives exactly $4^h$ boards above **each** single-mark board. [The counting argument](SwitchCounts.lean) counts binary words. Only `switch_count` invokes the earlier formula, at $h=0$, to evaluate the number of single-mark boards. |

The functions `encode` and `decode` are executable. At the board level Lean uses classical choice to select the unique matching proved to exist. The formalization proves the maps and their behavior without providing an executable whole-board converter.

[ReviewSwitches.lean](ReviewSwitches.lean) also states the two inverse identities using [a separate matching specification](previous/Review403080.lean). Its target reads directions directly from crossing edges, compares neighboring lengths, applies the three endpoint cases and checks which edges stay fixed. This checks the statement against another specification while reusing the proof.

## Verification and limits

[The independent small-board checker](verify_switches.py) enumerates original edges, extracts the route from each actual board and checks the round trip. It verifies that each single-mark board occurs with every bit word exactly once, and tests the explicit interior switch rule. Run from the project root with Python 3.10 or newer.

~~~powershell
python -B problems/a403080/check_lean.py
python -B problems/a403080/verify_switches.py
~~~

The first command uses [Lean 4.36.0](README.md#lean-boundary) and a fresh build directory. All 31 switch-related axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. In a disposable copy I changed the left region to store the last direction instead of the first. Lean rejected the inverse proof in `shrink_ok`.

The second command performs finite checks. On $4\times4$ it scanned 56 boards and found 16 eligible matchings with extra marks in four families. On $6\times6$ it scanned 56,568 boards and found 1,216 eligible matchings in 208 families across all patterns with extra marks.

The argument uses one freely placed mark on the odd line beyond $E$. When that line also has a prescribed multi-mark pattern, the single attachment $y$ no longer suffices. A further question is which switches survive the [two-line interaction](TWO_LINES.md).
