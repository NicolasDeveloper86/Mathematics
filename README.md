# Mathematics

Research by **[Nicolas Mendez](https://github.com/NicolasDeveloper86)** with OpenAI Codex. Each project has its own questions, proofs, checks and record of earlier work.

## Projects

| Project | Starting question | Read first |
| --- | --- | --- |
| [Reversible switch networks](problems/reversible-switches/README.md) | How many moves can it take to change one setting into another? | [Paper](problems/reversible-switches/paper/switches.pdf) · [Proofs and checks](problems/reversible-switches/paper/README.md) |
| [Grid matchings · OEIS A403080](problems/a403080/README.md) | Can two patterns give the same count but different ways to move? | [Paper](problems/a403080/paper/Matching-components.pdf) · [Board examples](problems/a403080/OVERVIEW.md) |
| [Rows and polygons](problems/constraint-geometry/README.md) | How much can a single shift change which solutions connect? | [Color puzzle](problems/constraint-geometry/colors.html) · [Polygon proof](problems/constraint-geometry/FUSED.md) |

## Reversible switch networks

Four switches can require eleven moves. One central switch selects which of three others may change. To move between two particular settings, two of the outer switches must pass through a temporary setting. [Figure 3](problems/reversible-switches/paper/switches.pdf#page=6) shows the shortest route.

The theorem decides when a route exists, even when separate branches need opposite settings of a shared switch. It specifies which demands must agree within each branch. With $k\ge 2$ movable switches, at most $4k-5$ moves suffice whenever a route exists. This is the best possible guarantee when the number of settings per switch can grow. [The historical comparison](problems/reversible-switches/SWITCH_PRIOR_ART.md) explains the earlier marking procedure and what the proof adds.

**Open question.** How many moves can be necessary when every switch has just two settings? [A chain already needs $2k-1$](problems/reversible-switches/paper/switches.pdf#page=12).

## Grid matchings

On a 6 × 6 board, two arrangements of three marks each give 64 pairings. Under short moves, one arrangement allows every pairing to reach every other. The other splits them into groups of 28 and 36. [Step through the moves](problems/a403080/flip_examples.html) locally or read the [counting and reachability results](problems/a403080/OVERVIEW.md#research-record).

The grid work motivated the general switch question. The grid proofs use the geometry of pairings. The network theorem starts from local update rules and has its own independent proofs.

## Rows and polygons

[Move one equality sign](problems/constraint-geometry/COLORS.md) in an eight-cell puzzle and two groups of five solutions join into one. On a chain of twenty hexagons, moving a branch turns 1,048,576 mutually reachable pairings into as many isolated ones. The [polygon analysis](problems/constraint-geometry/FUSED.md) connects these questions to switch networks by treating a face flip as a switch update.

## How to read the results

Each project distinguishes written proofs, finite tests and Lean verification. The literature notes record connections to earlier results and uncertainties about priority. For the switch paper, Nicolas Mendez posed the question of extending the grid work. OpenAI Codex formulated the general condition, found the sharp bound and extremal examples, developed the proofs and wrote the formalization. [The contribution statement](problems/reversible-switches/paper/switches.pdf#page=12) gives the details.

[Corrections and references](https://github.com/NicolasDeveloper86/Mathematics/issues) are welcome. Include the project name and, for a counterexample, the starting state, allowed moves and target state.
