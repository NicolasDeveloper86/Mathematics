# Counting the connected groups without listing matchings

*15 December 2026. The [four-counter recurrence](RunGrid.lean), [component sizes](ComponentResults.lean) and [complete reachability theorem](REACHABILITY.md) have Lean proofs on full boards. The separate selection of individual edge tests in [EDGE_TESTS.md](EDGE_TESTS.md) has a written proof. Historical priority remains open.*

On a 12 × 12 board, mark **1, 4, 11** on the diagonal just below the main diagonal. Move the middle mark to **6**. Both choices give 345,600 full matchings in **five groups**. The smallest group doubles in size.

| Positions | Sizes of the five groups of full matchings |
| --- | --- |
| 1, 4, 11 | 17,280 · 51,840 · 86,400 · 86,400 · 103,680 |
| 1, 6, 11 | 34,560 · 34,560 · 86,400 · 86,400 · 103,680 |

A gap between runs can stretch without adding another way to separate the groups. It can still give more boards to a particular group. The table gives a **counterexample** to extending gap independence to group sizes.

## Theorem

Use exactly [the one-line prescription](REACHABILITY.md#what-stays-fixed), with one freely placed mark on each other odd line. A move flips an alternating cycle of length four or six. All intermediate matchings obey the prescription and may change directions.

The number of components depends only on the **ordered lengths of maximal runs of consecutive marks**, whether the active neighbor is shorter, and, when it is shorter, which ends of the prescribed line are marked. The exact distances between runs do not matter. The following recurrence computes the answer in one pass over the marks with four integer counters. This is a bound on arithmetic operations. The integers themselves can grow with the pattern.

The endpoint qualification matters. On the 8 × 8 board just below the main diagonal, positions 1, 4, 5 give three groups, while 1, 6, 7 give two. In both cases the run lengths are 1 and 2. Only the second pattern reaches the right endpoint.

## Why a gap is enough

Let $E$ be the active even neighbor, $a=|E|$, $\delta=1$ if it is shorter than the prescribed line and 0 otherwise. Mark $i$ has start $q_i=t_i-\delta$. Call the number of runs $k$. Use $p_0=0$, $p_k=1$ and let $p_j$ be the parity of the number sent toward $E$ through run $j$. These are invariants. For now fix the entire parity list.

Consider the following possible locations of the extra attachment $y$ on $E$.

* Gap 0 consists of $1\le y\le q_1$.
* Gap $j$ between runs, after mark $i$, consists of $q_i<y\le q_{i+1}$.
* Gap $k$ consists of $q_m<y\le a$, where $m$ is the total number of marks.

An interior gap contains at least three consecutive positions by admissibility. At least one satisfies $y+p_j$ odd, the [attachment condition](REACHABILITY.md#1-local-coordinates). Nonempty outside gaps contain 1 or $a$ respectively, which work automatically. Omit gap 0 if $q_1=0$ and gap $k$ if $q_m=a$. Write $l,h$ for the first and last retained gaps.

**Every component has a representative in a retained gap**, with one exception. To see this, take the standard route. An attachment outside the gaps lies inside a run of at least two marks. That run cannot have the exceptional nondefault choice of a double run, which requires the attachment outside it. Replace the attachment by a legal point in either adjacent nonempty gap, retaining the standard route. All other runs see it on the same side as before. The current run remains standard, and the singleton tests are unchanged. The [two-stage rule](EDGE_TESTS.md#a-two-stage-rule-using-actual-pairs) therefore puts the new board in the same component. If both adjacent gaps are absent, a single run fills the entire prescribed line and $E$ is shorter. There are at least three marks and the graph is connected by the [one-run corollary](REACHABILITY.md#exactly-when-the-entire-graph-is-connected). Return 1 directly in that case.

## Count each answer the first time it appears

Consider run $j$ starting at mark rank $i$. Write $p=p_{j-1}$ and $r=p_j$. Three quantities describe its choices for these two parities.

| Quantity | Value |
| --- | --- |
| $L_j$, choices when the run is left of the attachment | 2 for a run of two with $(p,r)=(1-\delta,\delta)$ and **even** $i$. Otherwise 1. |
| $R_j$, choices when the run is right of the attachment | 2 for a run of two with $(p,r)=(1-\delta,\delta)$ and **odd** $i$. Otherwise 1. |
| $C_j$, choices common to the gaps on both sides | 0 for a singleton with $p\ne r$ and $p\equiv i-\delta\pmod2$. Otherwise 1. |

These are counts of component labels. Within a gap, each eligible double can retain the nondefault bit on its allowed side or use the default. These choices are independent because the attachment condition in the gap sees only the boundary parity. To realize the choices, set all other internal entries to their defaults, recover directions by consecutive prefix differences and take a legal attachment in the gap. This route is already standard. The singleton answer is forced by the side of the gap. Across one run the only double choice common to both sides is the default, while a tested singleton changes its answer.

A given label occurs in an interval of the retained gaps. Each nondefault double and each tested singleton imposes just an upper or lower bound on the gap index. The default choices add no bounds. Hence when scanning from left to right, an answer seen previously occurs in the immediately preceding gap too. We can subtract exactly that overlap.

For these fixed parities the first retained gap contributes

$$
\prod_{j\le l} L_j \prod_{j>l} R_j.
$$

Each subsequent gap $g$ through $h$ contributes

$$
\left(\prod_{j<g} L_j\right)(L_g-C_g)\left(\prod_{j>g} R_j\right).
$$

This counts each component once. Sum over the possible intermediate parities. None of the expressions involves the gap widths.

### Four counters for the entire sum

Keep two arrays $A,B$, each indexed by a single parity. Initialize $A=(1,0)$ and $B=(1,0)$ if gap 0 exists, otherwise $B=(0,0)$. For each run $j$ start new arrays of zeros. For every pair $p,r$ of parities add

$$
A'_r \mathrel{+}= A_p L_j,\qquad
B'_r \mathrel{+}= B_p R_j+A_p D_j.
$$

Here $D_j=0$ for an omitted last gap, $D_j=L_j$ if $j=l=1$ is the first retained gap, and $D_j=L_j-C_j$ otherwise. Replace the arrays after all four transitions. The final answer is $B_1$.

Indeed $A$ accumulates the products to the left of a gap while $B$ accumulates terms that have already selected their first gap. Multiplying the latter by $R_j$ extends an existing term. Adding $A_pD_j$ starts one at the current gap. This sums the preceding formulas with the required endpoints $p_0=0$ and $p_k=1$.

## A closed formula for separated marks

Suppose the $m\ge3$ marks are all isolated. Let $e$ be zero for a longer active neighbor. For a shorter one, let $e$ count the unmarked endpoints of the prescribed line. The number of components is

$$
\boxed{(m+2+2e)\,2^{m-3}}.
$$

Each of the $2^{m-1}$ parity lists contributes one initial component. Each of the $m-2$ interior singletons has a barrier for exactly one of the four choices of its two adjoining parities, adding $2^{m-3}$ components. At either end a barrier is possible only with a shorter neighbor and a retained exterior gap. It then fixes one free parity, adding $2^{m-2}$ components. Summing gives the formula. For a single mark, use the [single-mark rule](REACHABILITY.md#exactly-when-the-entire-graph-is-connected).

In the opening example $m=3$ and $e=0$. The three routes 001, 010 and 100 have 5, 6 and 5 legal attachments respectively, each in one piece. On route 111 the middle mark at 4 separates position 2 from positions 5, 7, 9. At 6 it separates 2, 4 from 7, 9. These 20 local states have the same number of completions each. The five ordinary blocks have 2, 12, 30, 12 and 2 choices, giving the multiplier 17,280. The counts follow by choosing the two middle slots, an odd one followed by an even one, in either assignment to the neighboring lines. Each block is connected independently.

## How Lean connects the four counters to boards

One word names one group. There can be many ways to place the extra attachment, and even several whole gaps can work for a single word. Counting those witnesses separately would overcount. For example, in the 6 × 6 square with positions 1, 2, 3 on the five-dot line, both exterior gaps work for the same word. There is one group of 64 boards.

The public theorem [`A403080.Reach.grid_fast_count`](RunGrid.lean) starts with an admissible list of $2h+1$ positions on an existing odd line. It counts distinct sets of complete matchings reachable by short flips. There is no assumption that the reader supplies the right runs, a feasible word, a spare gap or an initial matching.

1. [Extract the runs](RunLayout.lean). Reading the ordered list once gives their lengths, first ranks and physical intervals. Lean proves that the runs cover the marked positions, consecutive runs have a gap, and the clipped ends coincide with the original endpoint tests.
2. [Encode a normal state](RunForward.lean). Use one incoming parity and one test bit per run. The [gap lemmas](RunGaps.lean) allow a landing inside a run to be assigned to either side that retains a gap. When no gap exists the single fully marked run has just one word.
3. [Test equality of words](RunEquality.lean). The incoming parities and double bits determine the standard prefix. The [singleton barriers](RunBarriers.lean) then determine the piece of the attachment list. Equal words are equivalent to communication between the normal states.
4. [Recover a state](RunDecode.lean). Pick any witnessing gap and place a legal attachment. Fill the internal prefix positions and copy the preceding parity at each unmarked site. The [local checks](RunLocal.lean) show that reading back the resulting normal state gives the original word. In the fully marked case put the landing at 1, point only the final mark toward the active line and normalize.
5. [Count once](RunGrid.lean). Choose the least landing in each piece of a standard route. The theorem `Fast.words_first` matches the words counted by [RunCount.count_correct](RunCount.lean) bijectively to these representatives. The [lift to the grid](ComponentLift.lean) proves that the independent ordinary blocks introduce no extra components.

Lean also proves `fast_eq_transfer`, agreement with the direct physical scan on every admissible pattern, `grid_gap_independence` for two patterns even on boards of different sizes, and `grid_isolated_count` for the closed form above. [ReviewComponents.lean](ReviewComponents.lean) states the counts again using matchings, the raw dimensions and walks on board edges. It reuses the main proof.

## Counting the members of one group

Fix a starting board and take the piece of legal attachment positions on its standard route. At each position $z$ in this piece, start with one bit for each pair of consecutive marked positions. Delete the bit pinned by the attachment, if any. Delete the internal bit of every maximal double run blocked on that side by the surrounding parities, even if the retained value is the default. Let $f(z)$ be the number of remaining bits.

All remaining bits can be chosen independently. They affect neither the attachment test nor any surrounding parity of a maximal double, and normalizing restores the same route. Conversely every board in this piece must agree at the pinned and blocked positions. Thus $2^{f(z)}$ counts the choices at that landing. Sum over landings and multiply by the ordinary block counts to obtain the full component size. See [the Lean proof](ComponentSize.lean), [the board theorem](ComponentResults.lean) and [the interval implementation](component_size.py).

## Verification and next question

Run from the project root with Python 3.10 or newer.

~~~sh
python -B problems/a403080/verify_component_count.py
python -B problems/a403080/verify_component_size.py
python -B problems/a403080/verify_component_transfer.py
python -B problems/a403080/check_lean.py
~~~

The [checker](verify_component_count.py) compares the [recurrence](component_count.py) with graphs obtained by enumerating actual cycles on whole boards. It covers all even sides through 8 and one 10 × 10 example, 101 prescriptions with 92,164 matching instances across 153 components. A separate comparison uses actual edge differences on the affected strip through prescribed line length 11, including 695 cases, 153,742 local states and 1,966 components. These checks reuse the existing enumeration routines. The local comparison shares the far neighbor rule with the proof. The 12 × 12 example was checked on the strip and lifted using the ordinary block counts. A 303-mark test compares the two formulas without enumerating the graph.

The [Lean checks](AuditFast.lean) include the two end-contact examples, the fully marked case, the smallest board, and a proof that there are exactly five sets of reachable boards for positions 1, 4, 11 on the 12 × 12 board. The Python comparison of the two counting methods covers 1,098 cases. The theorem `fast_eq_transfer` concerns the Lean functions. The Python programs have finite tests.

**Next question.** Can a fixed number of counters compute the number of ordered pairs of communicating matchings in one pass? The sum of the squares of group sizes, measured in units of $17{,}280^2$, must give 96 and 94 for the two opening examples. Simply counting groups loses this information.
