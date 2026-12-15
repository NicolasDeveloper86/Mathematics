# Mathematics

This repository collects mathematical research by [NicolasDeveloper86](https://github.com/NicolasDeveloper86) with OpenAI Codex. The first project studies how local constraints change the number of ways to pair the dots of a grid. It includes written proofs, Lean 4 formalizations and independent Python checks.

**[Prescribed marks and short flips on the triangular grid](problems/a403080/paper/Matching-components.pdf)** · 13-page research draft · 15 December 2026

The paper explains why two choices of marks can allow the same number of boards yet divide them into different groups. Lean proves which boards can reach each other, how many groups there are and how large each group is.

[Main Lean theorem](problems/a403080/RunGrid.lean) · [Guide to the proof](problems/a403080/COMPONENT_COUNT.md#how-lean-connects-the-four-counters-to-boards) · [Verification instructions](problems/a403080/README.md#lean-boundary) · [Earlier illustrated introduction](problems/a403080/previous/Two-fewer-diagonals.pdf) · [Prior work](problems/a403080/REACHABILITY_PRIOR_ART.md)

## Can moving a few dots change the whole board?

Pair every dot of an even square grid with a neighbor to the right, below or diagonally down and right, allowing pairs to be read in either direction. A dot paired horizontally or vertically is **marked**. When we prescribe marks on one odd-length diagonal and leave one mark on every other odd-length diagonal, moving those prescribed marks among valid patterns of the same size never changes the count.

On a 6 × 6 board, choose the five-dot diagonal just below the main diagonal. Marking position 1 there gives 16 pairings. Marking 1, 2, 3 gives 64. Marking all five gives 256. The [Lean proof](problems/a403080/Switches.lean) explains the factor of four by giving two independent, reversible switches for each extra pair of marks.

**What if we prescribe marks on two lines?** On a 6 × 6 board, take the two five-dot lines alongside the main diagonal. Number each from the top left. Keep one mark anywhere on every other odd-length line.

| Marks on the first line | Marks on the second line | Complete pairings |
| --- | --- | ---: |
| 1, 2, 3 | 1, 2, 3 | 88 |
| 1, 2, 3 | 1, 2, 5 | 76 |

Moving just one mark removes 12 possibilities. The two lines can compete for the same partners. When the lines have no shared neighbor the simple multiplication rule survives. When they do, the proof counts precisely which choices interfere.

The result also gives a formula for the **third-highest possible score** on any even square board of side at least four, where each diagonal pair scores one point. On a 6 × 6 board, 4,056 pairings score eight. [OEIS A403080](https://oeis.org/A403080) already lists this number. The proposed contribution is a general explanation and formula.

## Which pairings can reach each other?

Keep the marked positions fixed and rearrange two or three pairs around a loop at each step. On the 6 × 6 board all 64 pairings with marks 1, 2, 3 can reach each other. Moving just the last mark to 5 gives another 64 pairings, now in two separate groups of 28 and 36.

The [complete one-line rule and proof](problems/a403080/REACHABILITY.md) allow marks to change which side they point to. A third consecutive mark can help two neighbors exchange directions. A run of exactly two can get stuck. Once the directions have been put in standard form, two consecutive unavailable positions for the extra attachment separate the groups. The [path algorithm](problems/a403080/flip_boards.py) constructs every intermediate pairing for a reachable pair. Open the [interactive examples](problems/a403080/flip_examples.html) locally to step through a detour and a blocked exchange.

## Research record

| Question | Result and evidence |
| --- | --- |
| [What happens on one prescribed line?](problems/a403080/previous/PENULTIMATE.md) | Position independence and a factor of four per two extra marks, for each valid pattern. Written proof and Lean formalization. |
| [Why a factor of four?](problems/a403080/SWITCHES.md) | Following a suggestion from James Propp, two independent reversible switches per extra pair explain the factor of four. [Lean proves the bijection](problems/a403080/Switches.lean) and confines changes to four consecutive diagonals. [A separate statement check](problems/a403080/ReviewSwitches.lean) and exhaustive 4 × 4 and 6 × 6 tests also passed. |
| [What happens on two lines?](problems/a403080/TWO_LINES.md) | Written proof for arbitrary admissible patterns. All 13,848 two-line prescriptions through 10 × 10 checked against direct grid counting. |
| [How many matchings have four fewer diagonal edges?](problems/a403080/FOUR_FEWER.md) | Written proof. Lean verifies the algebra from the finite sums onward. The combinatorial reduction remains to be formalized. |
| [Do two-line counts predict three-line counts?](problems/a403080/THREE_LINES.md) | The simplest product predicts 165 where exactly 164 boards work. Keeping track of where the middle line sends its marks restores the product rule. |
| [What was already known?](problems/a403080/PRIOR_ART.md) | The [line-graph reduction](problems/a403080/LINE_GRAPH.md) explains the local powers of two using an older theorem. The review found no earlier account of this specific attachment pairing. Priority remains unsettled. |
| [Can small moves do the same thing?](problems/a403080/SHORT_FLIPS.md) | Preserving marks 1, 2, 5 on the 6 × 6 example splits 64 matchings into groups of 28 and 36 under four- and six-edge flips. A switch crosses between the groups. Written proof of a gap bound and exhaustive small-board checks. |
| [Which matchings can reach each other?](problems/a403080/REACHABILITY.md) | [Lean proves the complete criterion and decision procedure](problems/a403080/Reachability.lean) for all sizes with one prescribed odd line and changing directions. A [separate specification check](problems/a403080/ReviewReachability.lean) and [direct grid tests](problems/a403080/verify_reachability.py) also cover the move rule. |
| [Has this rule appeared before?](problems/a403080/REACHABILITY_PRIOR_ART.md) | Earlier work includes the eight-edge butterfly exchange and studies detours. The search found no equivalent complete rule under these prescriptions. [Two examples and a simpler test](problems/a403080/EDGE_TESTS.md) show how the direction parities determine which pairs to inspect. Written proof and grid checks. |
| [How many groups are there?](problems/a403080/COMPONENT_COUNT.md) | [Lean proves the four-counter formula on full boards](problems/a403080/RunGrid.lean), including gap independence and a closed formula for isolated marks. A [second statement](problems/a403080/ReviewComponents.lean) counts sets defined by walks on actual edges. |
| [How large is each group?](problems/a403080/COMPONENT_COUNT.md#counting-the-members-of-one-group) | Summing powers of two over legal attachment positions gives the exact size. [Lean proof](problems/a403080/ComponentResults.lean) and [direct comparisons](problems/a403080/verify_component_size.py). Moving one mark can double the smallest group without changing the group count. |

## Reproduce the results

Run these commands from the repository root with Python 3.10 or newer. The first command uses Lean 4.36.0 to compile the proofs and check 128 axiom reports. The remaining commands use only the Python standard library. See the [research notebook](problems/a403080/README.md) for the full test suite.

```sh
python -B problems/a403080/check_lean.py
python -B problems/a403080/verify_switches.py
python -B problems/a403080/verify_prior_art.py
python -B problems/a403080/verify_reachability.py
python -B problems/a403080/verify_component_count.py
python -B problems/a403080/verify_component_size.py
python -B problems/a403080/verify_component_transfer.py
```

## Background and review

Dawid Ryłko posed the original problem. Aarush Vankadari and Neon proved the maximum-score count. The [earlier contribution to math-conjectures](https://github.com/aarushvan/math-conjectures/pull/3) covers the one-line count and second-highest score. This independent repository also contains the later switch construction and extensions. See [sources and credits](problems/a403080/SOURCES.md) and the [license for the earlier material](problems/a403080/previous/LICENSE).

Historical priority remains open. [Issues](https://github.com/NicolasDeveloper86/Mathematics/issues) are welcome, particularly references to equivalent results, counterexamples and corrections. For a board example, include the side length, diagonal offsets and marked positions so others can reproduce it.

## Next investigation

**How likely are two boards to communicate?** Count ordered pairs of matchings in the same group. This gives the sum of the squares of group sizes. Can a fixed number of counters compute it directly from the marks and gaps? Start with the [two 12 × 12 distributions](problems/a403080/COMPONENT_COUNT.md).

**Which switches survive when a second line carries prescribed marks?** The verified one-line map uses one attachment from the far side. Start with two neighboring patterns that have a single common starting value. Test whether the single-line switches can be modified to avoid the shared target. Compare that case with the first pair of consecutive coincidences, where the factor becomes 15/16.

**Can we count every matching with six fewer diagonal pairs?** Use the four columns of the [three-line example](problems/a403080/THREE_LINES.md) to keep track of the directions taken by the middle marks. First sum over all three-mark patterns on an 8 × 8 board. Then try to derive the general expression from those cases. A separate formalization task is to connect the two-line argument to the Lean board model.
