# Reversible switch networks

[Mathematics](../../README.md) · [Paper](paper/switches.pdf) · [Theorem and examples](SWITCHES.md) · [Historical comparison](SWITCH_PRIOR_ART.md) · [Reproduction guide](paper/README.md)

**[Nicolas Mendez](https://github.com/NicolasDeveloper86)** · Research draft · 15 December 2026

## Why four switches can take eleven moves

A center switch selects which of three outer switches may change. The center can move when the outer switches all belong to one of two allowed sets of symbols. To get from all $X$ to all $Y$, at least two outer switches must first take the shared intermediate value $H$. Five outer changes and six center changes are necessary. [Figure 3](paper/switches.pdf#page=6) shows a route of exactly that length.

## What the theorem says

Mark a switch when its neighbors can enable it, treating switches already marked as freely adjustable. Repeat until no further switch qualifies. The record of a setting consists of its unmarked switches and their values.

Separate branches can prefer different settings of a shared switch. Within each branch, the neighbors that use it must share at least one setting that preserves permission to move. Under this condition, two settings communicate exactly when their records agree. For $k\ge2$ marked switches, the maximum distance over all such networks is $4k-5$ when the number of symbols may grow.

[Theorem 1](paper/switches.pdf#page=2) gives the precise assumptions. [Theorem 5](paper/switches.pdf#page=7) identifies the boundary for binary rules with a consistent direction of influence for each input. A four-switch loop illustrates the failure outside the hypothesis.

## How this project relates to the others

The [grid matching problem](../a403080/OVERVIEW.md) led to the question. Its switches rearrange pairs of dots. The general theorem allows arbitrary networks with local permission rules and has no dependency on the grid proofs. The [polygon project](../constraint-geometry/FUSED.md) applies the theorem after translating face changes into switches.

The [marking process and important special cases](SWITCH_PRIOR_ART.md) have precedents. A [three-switch example](SWITCH_PRIOR_ART.md#an-example-that-distinguishes-the-claims) distinguishes our result from two of them. The exact historical priority of the proposed extensions remains open.

## Proofs and checks

The [switch proof](SwitchReach.lean) checks in Lean 4.36.0 with core Lean only. Its inputs are an arbitrary network with a finite covering list, a symbol alphabet, local permission tests and the stated compatibility condition. The formalization includes the tree specialization, the finite-round test, the [linear construction](SwitchLinear.lean), the [sharp upper bound](SwitchSharp.lean) and the [matching lower bound on stars](SwitchStar.lean). See [the statement guide](SWITCHES.md#general-theorem) and [the audit instructions](paper/README.md). All 21 named axiom reports use only subsets of propext, Classical.choice and Quot.sound.

The obstruction on every cycle has a written proof. The formal sharpness example uses $k+3$ symbols. The construction in Section 6 reuses some symbols and needs only $\max(3,k)$.

| Check | Scope of the passing run |
| --- | --- |
| [Switches](check_switches.js) | 746,542 assignments of local tests, 23,014,948 settings and three counterexamples |
| [Historical comparisons](check_prior_art.py) | All 4,096 three-bit rule tables, comparing whole partitions and the Boolean trapspace computation |
| [Sharp distances](check_linear.py) | 472,040 starting cases, 8,506,650 ordered pairs and exact star distances for 2–9 switches |

## Contributions

Nicolas Mendez initiated the project and asked whether the behavior observed on grids extended to other systems. OpenAI Codex formulated the branch condition, found the sharp bound and examples attaining it, developed the proofs, wrote the Lean code and computational checks, compared the literature and drafted the paper. [Section 12](paper/switches.pdf#page=12) records these roles and credits James Propp for the suggestion that motivated the earlier grid work.

## Next questions

**Next switch question.** With only two symbols per site, how long can a shortest route be? Section 12 gives a path requiring $2k-1$ updates. Compare this with the largest distances among the small binary trees in [the enumerator](check_switches.js).

**Next historical question.** Does a published criterion guarantee that mutual reachability in the trapping graph gives actual asynchronous reachability for controlled flips with branch-dependent preferences? Use the [three-switch example](SWITCH_PRIOR_ART.md#an-example-that-distinguishes-the-claims) as a first test of any proposed equivalence.
