# Has the complete reachability rule appeared before?

*Review completed 15 December 2026. [Theorem and proof](REACHABILITY.md) · [Edge tests and certificates](EDGE_TESTS.md) · [Earlier counting review](PRIOR_ART.md)*

**I found no earlier statement or direct derivation of the complete rule in the sources checked.** I did find earlier work on the very same local exchange, on replacing it by smaller moves, and on treating a family of allowed cycles as a graph of matchings. The strongest candidate for a contribution is the explicit classification under the continuing mark constraints. Historical priority remains open.

On an 8 × 8 square the **same four pairs** need to be replaced by the **same four new pairs** in two examples. Moving a different mark from 1 to 3 changes the answer from impossible to possible in three steps. This is the test I would give a proposed older solution first.

## What a match would have to explain

Use the finite $2n$ by $2n$ grid of [Ryłko's A403080](https://oeis.org/A403080). Shearing or reflecting it gives a rhombus of the triangular lattice with free boundaries. A dimer is a pair, and a covering is a perfect matching. A mark is an endpoint of a horizontal or vertical pair in grid coordinates.

* On **one odd-length diagonal**, prescribe exactly one admissible list of marked positions. Every other odd-length diagonal carries exactly one mark at an unspecified position. These conditions hold at **every step**. A mark may change sides.
* Allow **any** alternating cycle of length four or six. This amounts to rearranging two or three pairs, including moves that change both some directions and the extra attachment.
* Decide for **each pair of eligible boards** whether a path exists, for every even size and every such prescription. A genuine equivalent could use other labels or give a general theorem that implies the [standard route and attachment test](REACHABILITY.md#the-rule) by substitution.

In particular a candidate must handle the detour at marks 1, 2, 3, the split at 1, 2, 5, the exceptional two-mark obstruction at 1, 4, 5, and the two pieces of one route at 1, 4, 7. Agreement on these examples would still need an all-sizes argument.

## The same eight edges

Both examples use the line just below the main diagonal. Write a 1 when a mark goes to the active even neighbor $E$ and a 0 otherwise. Hold the far-side attachment at 6 at both endpoints and keep unrelated blocks identical. Compare routes 001 and 010.

| Prescribed positions | Whole graph under the prescribed moves | Can these two boards reach each other? |
| --- | --- | --- |
| 1, 4, 5 | 48, 240 and 288 boards | No. The boards are in the groups of 48 and 288. Even allowing the attachment to move cannot help. |
| 3, 4, 5 | 576 boards in one group | Yes. At attachment 6 the routes 001 → 111 → 100 → 010 use three six-cycles. |

In zero-based row and column coordinates, walk around

~~~text
(4,3) (3,3) (4,4) (5,5) (5,4) (6,4) (5,3) (4,2) (4,3).
~~~

In both cases the four alternate edges starting with the first disappear and the other four appear. This is the known **butterfly**, a lozenge with a triangle on each side. Its geometry alone cannot tell us whether it can be simulated while retaining the prescription.

The shape of a six-cycle matters too. On the 6 × 6 board with marks 1, 2, 3, allowing every four-cycle and only six-cycles outlining a triangle of side two gives **five** groups of sizes 4, 12, 16, 16 and 16. Allowing every six-cycle connects all 64 boards. The [checker](verify_reachability_prior_art.py) reconstructs both comparisons from grid edges.

## Same lattice and related moves

| Source and status | Comparison |
| --- | --- |
| [Kenyon and Rémila (1996)](https://doi.org/10.1016/0012-365X(94)00304-2), via [Røising and Zhang, Fig. 1 and §3, Fig. 5](https://arxiv.org/pdf/2303.04817#page=3) | The lozenge, triangle and butterfly moves already occur in triangular-lattice work. [Fig. 5 and its discussion](https://arxiv.org/pdf/2303.04817#page=8) explicitly discuss when smaller moves suffice and when a butterfly is needed. The earlier paper was checked through later accounts. A four-pair move would directly settle the example above in both cases. |
| [Hartarsky, Lichev and Toninelli, Theorem 8 and §6](https://ems.press/content/serial-article-files/48377#page=7) | **Same free box and same length bound.** Taking both sides equal to $2n$ connects all unrestricted matchings. A path in the larger graph can violate the marks. The induced graph with marks 1, 2, 5 on the 6 × 6 example splits 28 + 36. |
| [Xu, preprint v3, 11 December 2026](https://arxiv.org/abs/2612.02204v3), [§2.1](https://arxiv.org/pdf/2612.02204v3#page=12), [Proposition 11.2](https://arxiv.org/pdf/2612.02204v3#page=56), [Table 2](https://arxiv.org/pdf/2612.02204v3#page=83) | **Direct precedent for the detour question.** The proposition relates expensive butterfly repair by four-edge moves on sufficiently large tori to nearby frozen patterns. The finite tests use boundary deletions and subsets of the elementary moves. The elementary triangle is a particular six-cycle. Our free board, continuing prescription and larger six-cycle family all matter. I compared statements and move definitions, without verifying the preprint's proofs. |
| [Emre, Jerison and Veomett, Theorem 1 and literature discussion](https://arxiv.org/pdf/2606.10152#page=10), [Appendix A](https://arxiv.org/pdf/2606.10152#page=40) | Reading each pair as a district of size two gives another vocabulary, recombination or ReCom. Their dimer theorem treats triangular domains and two-district moves. The appendix discusses additive invariants and locked configurations. Our two- and three-pair problem with prescriptions gives a concrete comparison below. It does not answer their broader speculation. |
| [Ioselevich, Ivanov and Feigel'man, §III](https://arxiv.org/pdf/cond-mat/0206451#page=4) and [Moessner and Raman, lecture notes, pp. 8–10](https://arxiv.org/pdf/0809.3051#page=8) | Crossing parities around holes and finer subdivisions under local dynamics are old ideas. The extra breaks here can occur on a free square even after the run parities are known. |

Other names for related four-pair exchanges include the [four-dimer move of Moessner and Sondhi](https://arxiv.org/pdf/cond-mat/0007378#page=3) and the [bow tie of Freedman, Nayak and Shtengel, Fig. 2](https://arxiv.org/pdf/cond-mat/0312273#page=3). No claim of priority for the shape, the use of parity, or the question of detours is warranted.

## A different graph that encodes the problem exactly

[The earlier reduction](LINE_GRAPH.md) uses an auxiliary ladder. Let $H$ be that two-path graph with the prescribed rungs and **without** deleting the rail edge at $y$. Its line graph $L(H)$ has one vertex for each edge of $H$, with adjacency for edges sharing an endpoint. Forget the opposite odd line $Y$ temporarily. A local board now leaves one vertex unmatched, namely the vertex representing position $y$ on the rail $E$.

**Direct fit to an older framework.** Add a new vertex joined to all rail vertices $E_y$ in $L(H)$. Its partner specifies $y$. Removing those two vertices leaves exactly $L(H_y)$. The omitted line $Y$ is then forced. Its partner for $y$ has position $f(y)$, the unique odd-positioned neighbor of $y$ on $Y$. Thus the perfect matchings of this single graph encode precisely the states of the affected block.

Retain a cycle $C$ avoiding the new vertex when $|C|/2\le3$. For a cycle through that vertex with neighbors $E_y,E_z$ use the condition

$$
|C|/2+|f(y)-f(z)|/2\le3.
$$

Each lost pair of the compressed cycle costs one original pair, including the crossing from $Y$. The extra term counts the diagonal pairs lost on $Y$ as its unmatched position changes. Both positions on $Y$ are odd and the intervening path changes its alternating pairing. Conversely a short flip projects to a single cycle since two disjoint cycles would already cost at least four pairs. Ordinary blocks are connected independently by [the full-board proof](REACHABILITY.md#proof).

This is precisely an instance of the matching graph defined by a cycle family in [Figueroa, Fresán-Figueroa and Rivera-Campo (online 2015)](https://doi.org/10.1007/s40590-015-0079-1). Their [Theorem 1 and counterexample, Theorem 2 and Corollary 1](https://www.researchgate.net/publication/284929468_On_the_perfect_matching_graph_defined_by_a_set_of_cycles) study necessary cycle spanning, closure under two-step detours and sufficient conditions for total connectivity. The framework fits exactly. Those results alone do not list the components of this family when it is disconnected.

### Why other ladder results do not immediately decide it

* [Misguich, Serban and Pasquier, Figs. 9 and 14](https://arxiv.org/pdf/cond-mat/0302152#page=10) describe a ladder of corner-sharing triangles and all eight local square moves. In the arrow description, an incoming external edge at a square corner adds one step to the four-step circuit. The four corners together give lengths 4, 6 or 8. The all-incoming case costs four pairs. Our rule excludes that move. [Rousochatzakis, Moessner and van den Brink, Appendix D](https://arxiv.org/pdf/1305.6488#page=9) and [Ralko and Rousochatzakis, Table II](https://arxiv.org/pdf/1505.01819#page=6) even exhibit a related square-kagome model where the minimal truncation at $x=1$ gives nonzero four- and six-loop amplitudes and zero eight-loop amplitude around an AA square. This local distinction predates the present work. Their network and dynamics do not represent the arbitrary missing rungs and moving attachment here.
* [Aichholzer et al., Theorem 3](https://arxiv.org/pdf/2508.18457#page=6) characterize when all matchings with one exposed vertex can communicate by sliding an edge into the vacancy. [Kakimura and Mishima](https://arxiv.org/abs/2409.11723) study labeled slides in triangular grid graphs. Unrestricted slides can leave the rail. In the blocked 8 × 8 case the vacancy can actually walk $E_6\to X_5\to F_5\to X_4\to E_4\to E_6$ using pivots $E_5,F_6,F_4,E_3,E_5$ respectively. Here subscripts denote physical positions. The first slide exposes mark 5, violating our rule. Restricting the vacancy to $E$ throughout would preserve every mark's direction under slides, ruling out genuine route changes.
* [Zhang and Qian, Theorem 3.4](https://arxiv.org/pdf/2011.07481#page=9) give a criterion for orientations with prescribed outdegrees and forbidden facial circuits. The ladder has **even** indegrees that can change between 0 and 2. The cost of a face reversal depends on the state. [Liang and Zhang, Theorem 2.11](https://arxiv.org/pdf/2608.16687#page=8) classify matchings of coronoids by flow across cuts using hexagonal face flips. The present line graph can contain triangles and our moves need not bound faces.

## How strong would an earlier invariant have to be?

The [two integer identities](EDGE_TESTS.md) show that no collection of fixed additive edge scores invariant under all allowed moves can distinguish all the components, even with arbitrary weights per individual edge. One witness is the butterfly above. The other is the 10 × 10 attachment gap. This is stronger than testing a few plausible choices of weights on these examples. It does not exclude general nonlinear tests, case distinctions or other encodings.

An alternative [two-stage test](EDGE_TESTS.md#a-two-stage-rule-using-actual-pairs) follows from the classification. First compute direction parities for each consecutive run. These select a few individual pairs whose presence must then agree. In particular two different components have some pair present everywhere in one and absent everywhere in the other. This last statement concerns an edge fixed **within a component**. An edge forced in every matching of the prescription cannot distinguish components.

Broader comparisons included [Bonamy et al., §2 and Theorem 6](https://arxiv.org/pdf/1904.06184#page=9) on four-cycles, [Barish and Shibuya, abstract](https://link.springer.com/chapter/10.1007/978-3-032-04700-7_4) on a fixed exact length, [Bošković, Theorems 1–2](https://arxiv.org/pdf/2607.16101#page=3) on bounds for clique and Fisher decorations, and [Gross and Yamzon, Theorem 3.12](https://math.illinois.edu/system/files/2021-04/N.%20Yamzon-1.pdf#page=10) on ideal inclusion for domino tilings of cubiculated regions. None of these statements produces the classification above by inserting the board dimensions or taking a special value of a length bound.

## Public records and search limits

* **OEIS.** The indexed [A403080 entry](https://oeis.org/A403080) and [data export, revision 9](https://github.com/oeis/oeisdata/blob/787d5dacd53a47f83d190713b2336a2702ccf5a8/seq/A403/A403080.seq) concern counts by score. [A401988](https://github.com/oeis/oeisdata/blob/main/seq/A401/A401988.seq) sums over the scores. [A401673](https://github.com/oeis/oeisdata/blob/main/seq/A401/A401673.seq) allows both diagonal slopes. The [author's notebook](https://github.com/dawidrylko/lattice-dimers/blob/21ac5f6d2b5c7f3ee62442454d7cbf370bd44286/notes/triangular-lattice/04-rectangles-by-diagonal-pieces.md) and [b-file](https://github.com/dawidrylko/lattice-dimers/blob/21ac5f6d2b5c7f3ee62442454d7cbf370bd44286/oeis/A403080/b403080.txt) supply numerical evidence for counting questions. Rechecking the penultimate formula against the last two entries of every row from 2 through 10 gave nine agreements. These tables do not describe paths. The live OEIS revision history was inaccessible.
* **GitHub on 15 December.** The A403080 query returned five PRs across all states, zero separate issues and eleven commit hits. The [earlier review](PRIOR_ART.md#github-and-oeis-evidence) lists the five PRs and earlier counting solutions. The additional commit hits include [our prior release](https://github.com/NicolasDeveloper86/Mathematics/commit/d43ecedf0ce5301cb574f58f4a87ab92caa78267), [Puckett_Math project 33](https://github.com/NoahPuckett-IO/Puckett_Math/blob/906315e65d1ea76f6ab758a1cf06f106912c9836/projects/33-OEIS-A403080-DiagonalMatchings/THEOREM_A403080.md) and [A403080-square-proof](https://github.com/bondgg621-web/A403080-square-proof/blob/e9a024be1021878d66e41dbc93dfe068b4e0614f/README.md). The last two address the maximum count. The first of those two also uses defects and rank parity. Our public [PR 3](https://github.com/aarushvan/math-conjectures/pull/3) is about counting. The prior release contains an obstruction and switches. Neither contains this complete reachability proof.
* **Additional GitHub searches.** Searched indexed default-branch code, commits and PRs using A403080 with flip, reachability or reconfiguration, also perfect matching reconfiguration, triangular lattice dimers and ergodicity. Inspected Ryłko's repository separately. [PR 195](https://github.com/dawidrylko/lattice-dimers/pull/195) proves a sign rule for counting. Two [matching](https://github.com/gsidoine/rewriting-graph-conjectures/pull/4) [PRs](https://github.com/gsidoine/rewriting-graph-conjectures/pull/9) about components deal with labeled multicovers. Code results included unrelated hexadecimal strings and missed projects found in commit messages. Hit counts describe returned results, with no guarantee of completeness.
* **Papers, books and theses.** Used web and arXiv literature searches, publisher and author copies, and references in later works including those of Røising–Zhang, Hartarsky–Lichev–Toninelli, Emre–Jerison–Veomett and Xu. Screened the Moessner–Raman lectures above, [Heinrich's thesis, chapter 4](https://perso.liris.cnrs.fr/marc.heinrich/data/phdManuscript.pdf#page=56) via indexed excerpts, and book catalog and Google Books results. Search phrases included triangular lattice dimer ergodicity, frozen configurations, butterfly repair, bow tie, constrained short flips, dimer ReCom, alternating cycle reconfiguration, monomer slides, line graphs of ladders, kagome arrows, even orientations, forbidden faces, fixed edges, Markov bases, resonance graphs and kinetic constraints. Also screened French, German and Chinese terms for local moves and perfect matchings.
* **Limits.** Search dates are 14–15 December 2026. No exhaustive access to subscription indexes, books, unindexed or private repositories, deleted revisions, unpublished proofs or all languages. Different terminology could hide an equivalent theorem. A posted preprint is evidence of an earlier statement even when its proof has not been independently checked. Lean verifies the [specified board theorem](REACHABILITY.md#what-lean-proves). It cannot establish historical priority.

**Suggested wording for review.** We give a complete criterion for reachability under alternating four- and six-cycles on a finite triangular grid with prescribed marks on one odd diagonal and one free mark on each other odd diagonal. We have not located this criterion in earlier work.

**Most useful remaining search.** Look for a general theorem that decides components by first fixing parity data and then testing individual edges that cannot change under the remaining moves. A result for a ladder with missing rungs, a vacancy restricted to one rail and simultaneous cycle changes could subsume the classification.
