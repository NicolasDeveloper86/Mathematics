# A403080 research notebook

[Mathematics](../../README.md) · [Board examples and research record](OVERVIEW.md) · [Open questions](OVERVIEW.md#next-investigation)

**Last research session — 15 December 2026.** Start with the [board example](OVERVIEW.md) or the [illustrated one-line proof](previous/Two-fewer-diagonals.pdf). The [source record](SOURCES.md) distinguishes the earlier public work from the extensions in this folder.

## Paper

[Prescribed marks and short flips on the triangular grid](paper/Matching-components.pdf) brings together the switching construction, the reachability rule and the two component formulas. Page 7 gives the size rule, pages 8–9 derive the four-counter calculation, and page 11 explains how Lean connects both counts to full boards.

The PDF is ready to read. To rebuild it from [the editable text](paper/paper.txt), run `python -B problems/a403080/paper/build_paper.py` from the repository root with Python 3.10 or newer, ReportLab 4 and the Cambria and Calibri fonts. The [build script](paper/build_paper.py) reads the fonts from `C:/Windows/Fonts` by default. Set `PAPER_FONTS` to use another font directory. The Lean proofs and Python tests run independently of the PDF build.

## Results

The [prior-art review](PRIOR_ART.md) compares the switch proof with earlier papers, books, OEIS records and public repositories. The [line-graph argument](LINE_GRAPH.md) recovers the local counts from a known theorem. The [short-flip obstruction](SHORT_FLIPS.md) and [fixed-route theorem](ATTACHMENTS.md) lead to the [classification with changing directions](REACHABILITY.md). Open the [interactive examples](flip_examples.html) locally to compare a successful detour with an impossible exchange.

| Scope | Main finding | Proof status |
| --- | --- | --- |
| [Maximum](previous/PROOF.md) | The maximum score on a $2n\times2n$ board is $2n(n-1)$. | Vankadari and Neon's result, formalized in [DiagonalGrid.lean](previous/DiagonalGrid.lean) |
| [One prescribed line](previous/PENULTIMATE.md) | Moving marks among valid patterns of the same size has no effect. Adding two marks multiplies the count per pattern by four. | Written proof, Lean proof and [separate specification check](previous/Review403080.lean) |
| [Two switches per extra pair](SWITCHES.md) | Each single-mark matching gives exactly one matching per switch setting. All changes stay within four consecutive diagonals. | [Lean proof](Switches.lean), [separate specification check](ReviewSwitches.lean) and exhaustive tests through 6 × 6 for the nontrivial cases |
| [Two prescribed lines](TWO_LINES.md) | Exact independence for separated lines. A weighted path count captures off-center interference. The main diagonal has a separate parity rule. | Written proof and direct grid tests |
| [Four fewer diagonal edges](FOUR_FEWER.md) | Closed formula for the third-highest score count for every $n\ge2$. | Written proof and [Lean verification of the finite sums and algebra](CoefficientAlgebra.lean) |
| [Three prescribed lines](THREE_LINES.md) | Conditional product identity and counterexample to multiplying the totals. | Written argument and [exhaustive example](witness.py) |
| [Four- and six-cycle flips](REACHABILITY.md) | A complete reachability test and path construction for one prescribed line, including simultaneous direction and attachment changes. | [Lean proof and verified decision procedure](Reachability.lean), [statement check](ReviewReachability.lean), written proof and independent grid enumeration. |
| [Comparison with earlier work](REACHABILITY_PRIOR_ART.md) | The same butterfly exchange can be possible or impossible by short moves. Fixed additive scores miss some separations. Run parities select [individual pairs that suffice](EDGE_TESTS.md). | Written consequences of the classification and finite certificates. The additional edge tests are outside the Lean proof. Priority remains open. |
| [Counting the components](COMPONENT_COUNT.md) | Four counters give the number of groups. Varying gap lengths can change group sizes even when the count stays fixed. | [Lean proof on full boards](RunGrid.lean), [statement check](ReviewComponents.lean) and [grid tests](verify_component_count.py). |
| [Measuring a component](COMPONENT_COUNT.md#counting-the-members-of-one-group) | Each permissible landing contributes a power of two times the number of independent fillings elsewhere. | [Lean proof](ComponentResults.lean) and [grid tests](verify_component_size.py). |

## Run the experiments

Use Python 3.10 or later from the project root. No Python packages or network are needed.

```powershell
python -B problems/a403080/witness.py
python -B problems/a403080/verify_switches.py
python -B problems/a403080/verify_prior_art.py
python -B problems/a403080/verify_short_flips.py
python -B problems/a403080/verify_reachability.py
python -B problems/a403080/verify_reachability.py --extended
python -B problems/a403080/verify_reachability_prior_art.py
python -B problems/a403080/verify_component_count.py
python -B problems/a403080/verify_component_size.py
python -B problems/a403080/verify_component_transfer.py
python -B problems/a403080/verify.py
python -B problems/a403080/verify.py --rows 8 --pairs 5
```

- `witness.py` constructs every 6 × 6 perfect matching, then classifies the boards. No counting formula is imported.
- [`verify_switches.py`](verify_switches.py) enumerates the original edges on 4 × 4 and 6 × 6 boards. It checks all nontrivial patterns for complete families, unique settings and the interior switch rule.
- [`verify_prior_art.py`](verify_prior_art.py) checks short flips directly, then compares 4,552 grid calculations with the line-graph theorem and checks free directions and the sharp gap examples.
- [`verify_short_flips.py`](verify_short_flips.py) constructs the full 10 × 10 example and tests the [fixed-route connectivity rule](ATTACHMENTS.md) against 429,343 local comparisons. This rule has a written proof.
- [`verify_reachability.py`](verify_reachability.py) checks both directions of the [general one-line criterion](REACHABILITY.md) on 92,164 full matching instances. Every prescription through 8 × 8 and the 10 × 10 example are included. The local checks through line length 9 extend through 11 with `--extended`. [Try the algorithm on whole boards](REACHABILITY.md#reproduction-and-limits).
- [`verify_reachability_prior_art.py`](verify_reachability_prior_art.py) compares the two-stage edge test with the raw components, checks the butterfly exchange and triangle move restriction, and verifies both signed identities in [Edge tests](EDGE_TESTS.md).
- [`verify_component_count.py`](verify_component_count.py) compares [the counting recurrence](component_count.py) to whole-board graphs and 695 local cases. It checks the 12 × 12 example on the affected strip and compares the two formulas on a line with 303 isolated marks.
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

The full run checks 128 axiom reports. Ten cover the earlier grid theorems, five cover their reviewer checks, 31 cover the switches, nine cover the algebra of the four-fewer calculation and 33 cover reachability. The remaining 40 comprise [12 component checks](AuditComponents.lean), [24 checks of the run calculation and its link to the grid](AuditFast.lean) and [four statements in the reviewer model](ReviewComponents.lean). The run rejects Lean warnings. The `--algebra-only` option skips all board proofs.

**One line.** Lean proves [the switch bijection](Switches.lean) from the original board model for all sizes. [The statement check](ReviewSwitches.lean) uses a separate specification of the edge sets, prescribed positions, switch word, attachment and unchanged edges. [The research note](SWITCHES.md#what-lean-proves) lists the theorems and the role of classical choice.

**Reachability.** [`A403080.Reach.complete_reachability`](Reachability.lean) proves both directions of the classification on full boards. The module also proves `canReach_correct` for a Boolean decision procedure and `flip_iff_cycle` for the equivalence of the edge count and alternating-cycle definitions of a move. [The proof guide](REACHABILITY.md#what-lean-proves) explains the coordinates and the [reviewer-side specification](ReviewReachability.lean). The Python path generator is tested separately.

**Component statistics.** [RunGrid.lean](RunGrid.lean) proves `grid_fast_count`, `fast_eq_transfer`, `grid_gap_independence` and `grid_isolated_count` for the physical prescription. [ComponentResults.lean](ComponentResults.lean) proves the count by scanning possible landings and the size of each reachable set. The [proof guide](COMPONENT_COUNT.md#how-lean-connects-the-four-counters-to-boards) explains how the proofs fit together. The Python implementations are tested separately.

**Worked examples.** [Lean checks all six illustrated boards](ReachExamples.lean), all three flips of the 6 × 6 detour, and the impossibility of joining the two 8 × 8 boards. [Open the viewer](flip_examples.html) locally to inspect the changed pairs.

**Four fewer diagonal edges.** `A403080.FourFewer.evaluate` proves that the expression called `expanded` equals `closedForm` for every $n\ge2$. The former is a rational sum. To finish this separate formalization, prove from the board model that the number of matchings at this level equals $M_n$ times that sum. In particular, Lean still needs the correspondence for a shared even neighbor and the count of its coincidences.

As a sensitivity check, replacing $4n-23$ with $4n-22$ in a disposable copy caused the proof of `oddCenter` to fail. The checked source uses $4n-23$.

## Continue from here

For connectivity, count ordered pairs of communicating boards directly. Can a scan with a fixed number of counters compute the sum of the squares of the component sizes? Use the [12 × 12 comparison](COMPONENT_COUNT.md) to distinguish the two distributions.

For the switches, test two prescribed lines with a shared neighbor. Start with a single common starting position and compare all four settings of one line while holding the routes on the other fixed. Record the first case where the two fillings request the same target. The one-line Lean proof uses a single far-side attachment at exactly this step.

The next counting target is six fewer diagonal edges. The small example in [THREE_LINES.md](THREE_LINES.md) rules out simply multiplying two-line effects. Start with three consecutive odd lines, condition on the routes of the three middle marks, and compare the resulting four separate counts against `grid_count`. Keep six fewer edges distinct from six fewer pairs of edges in the OEIS indexing.
