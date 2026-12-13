# A403080 research notebook

**Last research session — 13 December 2026.** Start with the [board example](../../README.md) or the [illustrated one-line proof](previous/Two-fewer-diagonals.pdf). The [source record](SOURCES.md) distinguishes the earlier public work from the extensions in this folder.

## Results

The [prior-art review](PRIOR_ART.md) compares the switch proof with earlier papers, books, OEIS records and public repositories. The [line-graph argument](LINE_GRAPH.md) recovers the local counts from a known theorem. The [comparison with short flips](SHORT_FLIPS.md) gives a new question about connectivity while keeping the prescribed marks fixed. Both notes have written arguments and finite checks.

| Scope | Main finding | Proof status |
| --- | --- | --- |
| [Maximum](previous/PROOF.md) | The maximum score on a $2n\times2n$ board is $2n(n-1)$. | Vankadari and Neon's result, formalized in [DiagonalGrid.lean](previous/DiagonalGrid.lean) |
| [One prescribed line](previous/PENULTIMATE.md) | Moving marks among valid patterns of the same size has no effect. Adding two marks multiplies the count per pattern by four. | Written proof, Lean proof and [separate specification check](previous/Review403080.lean) |
| [Two switches per extra pair](SWITCHES.md) | Each single-mark matching gives exactly one matching per switch setting. All changes stay within four consecutive diagonals. | [Lean proof](Switches.lean), [separate specification check](ReviewSwitches.lean) and exhaustive tests through 6 × 6 for the nontrivial cases |
| [Two prescribed lines](TWO_LINES.md) | Exact independence for separated lines. A weighted path count captures off-center interference. The main diagonal has a separate parity rule. | Written proof and direct grid tests |
| [Four fewer diagonal edges](FOUR_FEWER.md) | Closed formula for the third-highest score count for every $n\ge2$. | Written proof and [Lean verification of the finite sums and algebra](CoefficientAlgebra.lean) |
| [Three prescribed lines](THREE_LINES.md) | Conditional product identity and counterexample to multiplying the totals. | Written argument and [exhaustive example](witness.py) |

## Run the experiments

Use Python 3.10 or later from the project root. No Python packages or network are needed.

```powershell
python -B problems/a403080/witness.py
python -B problems/a403080/verify_switches.py
python -B problems/a403080/verify_prior_art.py
python -B problems/a403080/verify.py
python -B problems/a403080/verify.py --rows 8 --pairs 5
```

- `witness.py` constructs every 6 × 6 perfect matching, then classifies the boards. No counting formula is imported.
- [`verify_switches.py`](verify_switches.py) enumerates the original edges on 4 × 4 and 6 × 6 boards. It checks all nontrivial patterns for complete families, unique settings and the interior switch rule.
- [`verify_prior_art.py`](verify_prior_art.py) checks short flips directly, then compares 4,552 grid calculations with the line-graph theorem and checks free directions and the sharp gap examples.
- `verify.py` uses a row-by-row search with explicit edge restrictions to test [counts.py](counts.py). The default checks every two-line prescription through 8 × 8. The extended run checks every such prescription through 10 × 10, including the one-mark cases and mirror images. This means 13,848 unordered choices of lines and their patterns, with an extra check that swapping their order leaves the answer unchanged.
- The same script uses the original unrestricted polynomial transfer from [verify_counts.py](previous/verify_counts.py) to compare the third entry on sides 4 through 12 by default, or through 16 with `--rows 8`. It also compares with nine published entries through side 20. The sum checks through $n=100$ only test algebraic simplification.
- The programs use exact integers and rational numbers. Larger exhaustive searches can be expensive.

### Example queries

From this folder in Python, use the line offset $d=\text{column}-\text{row}$. Mark positions are one-based along the line. Every other odd-length line has one unspecified mark.

```python
from counts import third, two_lines
from verify import grid_count

print(third(3))                                     # 4056
print(two_lines(3, -1, (1, 2, 3), 1, (1, 2, 5)))    # 76
print(grid_count(3, {-1: (1, 2, 3), 1: (1, 2, 5)})) # 76
```

## Lean boundary

The project uses `leanprover/lean4:v4.36.0` and Lean core. With the pinned executable available on PATH, run from the project root.

```powershell
python -B problems/a403080/check_lean.py
python -B problems/a403080/check_lean.py --algebra-only
```

The [lean-toolchain](lean-toolchain) file pins the version for users of elan. You can also supply the path to an installed Lean executable with `--lean PATH` or the `LEAN` environment variable. Build files are temporary. The runner checks the version, compiles the sources, counts the named axiom reports and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

The full run checks 55 axiom reports. Ten cover the earlier grid theorems, five cover their reviewer checks, 31 cover the switches including the new reviewer check, and nine cover the algebra of the four-fewer calculation. The run rejects Lean warnings. The `--algebra-only` option skips the board and switch proofs.

**One line.** Lean proves [the switch bijection](Switches.lean) from the original board model for all sizes. [The statement check](ReviewSwitches.lean) uses a separate specification of the edge sets, prescribed positions, switch word, attachment and unchanged edges. [The research note](SWITCHES.md#what-lean-proves) lists the theorems and the role of classical choice.

**Four fewer diagonal edges.** `A403080.FourFewer.evaluate` proves that the expression called `expanded` equals `closedForm` for every $n\ge2$. The former is a rational sum. To finish this separate formalization, prove from the board model that the number of matchings at this level equals $M_n$ times that sum. In particular, Lean still needs the correspondence for a shared even neighbor and the count of its coincidences.

As a sensitivity check, replacing $4n-23$ with $4n-22$ in a disposable copy caused the proof of `oddCenter` to fail. The checked source uses $4n-23$.

## Continue from here

For the switches, test two prescribed lines with a shared neighbor. Start with a single common starting position and compare all four settings of one line while holding the routes on the other fixed. Record the first case where the two fillings request the same target. The one-line Lean proof uses a single far-side attachment at exactly this step.

The next counting target is six fewer diagonal edges. The small example in [THREE_LINES.md](THREE_LINES.md) rules out simply multiplying two-line effects. Start with three consecutive odd lines, condition on the routes of the three middle marks, and compare the resulting four separate counts against `grid_count`. Keep six fewer edges distinct from six fewer pairs of edges in the OEIS indexing.
