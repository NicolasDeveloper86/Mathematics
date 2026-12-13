# Mathematics

This repository collects mathematical research by [NicolasDeveloper86](https://github.com/NicolasDeveloper86) with OpenAI Codex. The first project studies how local constraints change the number of ways to pair the dots of a grid. It includes written proofs, Lean 4 formalizations and independent Python checks.

[Illustrated introduction](problems/a403080/previous/Two-fewer-diagonals.pdf) · [Switch construction](problems/a403080/SWITCHES.md) · [Verification instructions](problems/a403080/README.md) · [Prior work](problems/a403080/PRIOR_ART.md)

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

## Research record

| Question | Result and evidence |
| --- | --- |
| [What happens on one prescribed line?](problems/a403080/previous/PENULTIMATE.md) | Position independence and a factor of four per two extra marks, for each valid pattern. Written proof and Lean formalization. |
| [Why a factor of four?](problems/a403080/SWITCHES.md) | Following a suggestion from James Propp, two independent reversible switches per extra pair explain the factor of four. [Lean proves the bijection](problems/a403080/Switches.lean) and confines changes to four consecutive diagonals. [A separate statement check](problems/a403080/ReviewSwitches.lean) and exhaustive 4 × 4 and 6 × 6 tests also passed. |
| [What happens on two lines?](problems/a403080/TWO_LINES.md) | Written proof for arbitrary admissible patterns. All 13,848 two-line prescriptions through 10 × 10 checked against direct grid counting. |
| [How many matchings have four fewer diagonal pairs?](problems/a403080/FOUR_FEWER.md) | Written proof. Lean verifies the algebra from the finite sums onward. The combinatorial reduction remains to be formalized. |
| [Do two-line counts predict three-line counts?](problems/a403080/THREE_LINES.md) | The simplest product predicts 165 where exactly 164 boards work. Keeping track of where the middle line sends its marks restores the product rule. |
| [What was already known?](problems/a403080/PRIOR_ART.md) | The [line-graph reduction](problems/a403080/LINE_GRAPH.md) explains the local powers of two using an older theorem. The review found no earlier account of this specific attachment pairing. Priority remains unsettled. |
| [Can small moves do the same thing?](problems/a403080/SHORT_FLIPS.md) | Preserving marks 1, 2, 5 on the 6 × 6 example splits 64 matchings into groups of 28 and 36 under four- and six-edge flips. A switch crosses between the groups. Written proof of a gap bound and exhaustive small-board checks. |

## Reproduce the results

From the repository root, use Python 3.10 or newer. The first two commands use only the standard library. The third requires Lean 4.36.0. See the [research notebook](problems/a403080/README.md) for the full test suite.

```sh
python -B problems/a403080/verify_switches.py
python -B problems/a403080/verify_prior_art.py
python -B problems/a403080/check_lean.py
```

## Background and review

Dawid Ryłko posed the original problem. Aarush Vankadari and Neon proved the maximum-score count. The [earlier contribution to math-conjectures](https://github.com/aarushvan/math-conjectures/pull/3) covers the one-line count and second-highest score. This independent repository also contains the later switch construction and extensions. See [sources and credits](problems/a403080/SOURCES.md) and the [license for the earlier material](problems/a403080/previous/LICENSE).

Historical priority remains open. [Issues](https://github.com/NicolasDeveloper86/Mathematics/issues) are welcome, particularly references to equivalent results, counterexamples and corrections. For a board example, include the side length, diagonal offsets and marked positions so others can reproduce it.

## Next investigation

**What determines the connected groups of matchings?** Test the [10 × 10 example](problems/a403080/SHORT_FLIPS.md#a-limit-of-this-invariant) by constructing its local moves. Determine when changing the extra attachment requires more than a six-edge flip, even if the directions stay fixed. For the historical comparison, look for near-perfect matchings of line graphs of ladders with one movable unmatched position.

**Which switches survive when a second line carries prescribed marks?** The verified one-line map uses one attachment from the far side. Start with two neighboring patterns that have a single common starting value. Test whether the single-line switches can be modified to avoid the shared target. Compare that case with the first pair of consecutive coincidences, where the factor becomes 15/16.

**Can we count every matching with six fewer diagonal pairs?** Use the four columns of the [three-line example](problems/a403080/THREE_LINES.md) to keep track of the directions taken by the middle marks. First sum over all three-mark patterns on an 8 × 8 board. Then try to derive the general expression from those cases. A separate formalization task is to connect the two-line argument to the Lean board model.
