# When can the extra attachment move?

*13 December 2026. Follow-up to [short flips](SHORT_FLIPS.md). Written proof and finite checks. The [Lean proof for changing routes](Reachability.lean) now includes the fixed-route attachment steps. This note gives the separate fixed-route formulation. Historical priority is open.*

On the 10 × 10 board, prescribe marks at positions 1, 4, 7 just below the main diagonal and one mark anywhere on every other odd line. A short flip replaces the alternating edges of a cycle of length four or six by the other edges on the same cycle. Keep the prescription throughout.

The 13,824 matchings split into **five connected components**. A 1 in the route means the corresponding mark points toward the main diagonal. The attachment is where the single mark from the opposite side meets the main diagonal.

| Route | Attachment positions in one connected component | Complete boards |
| --- | --- | ---: |
| 001 | 1, 3, 5, 7, 8, 10 | 3,456 |
| 010 | 1, 3 | 1,152 |
| 010 | 6, 8, 10 | 1,728 |
| 100 | 1, 2, 4, 6, 8, 10 | 3,456 |
| 111 | 1, 2, 4, 5, 7, 8, 10 | 4,032 |

Each mark is isolated. The [gap bound](SHORT_FLIPS.md#why-the-gap-matters) therefore prevents changes of route by any short flip. The only split within one route comes between 3 and 6 on the second and third rows.

## Fixed-route rule

Use the one-line prescription in [the switch proof](SWITCHES.md). Fix the direction of every prescribed mark for the duration of a path. List all possible attachment positions in increasing order. Break the list wherever the next position is **three or more** steps away. Two complete matchings with this route can be joined through matchings of the same route if and only if their attachment positions lie in the same piece.

In particular, when each prescribed mark is isolated this rule gives the complete classification, since the route cannot change. With adjacent marks, paths leaving the route can rejoin two pieces. The [general rule](REACHABILITY.md) handles that case.

### A short flip cannot jump over a break

Call the active line $E$ and the far odd line $Y$. A position $y$ on $E$ attaches to the unique odd-positioned neighbor $w(y)$ on $Y$. For odd $y$ it is $y$ itself. For even $y$ it is $y-1$ if $Y$ is shorter, or $y+1$ if longer.

Suppose a flip moves the attachment from $y$ to $z$ with $z-y\ge3$. Then $w(z)-w(y)\ge2$. The two different crossing edges belong to the cycle. The only crossings into $Y$ are these two edges in the union of the matchings, because $Y$ has one mark. Thus the cycle goes along $Y$ for at least two steps between them. Its remaining arc from $E_y$ to $E_z$ takes at least three steps by coordinate distance. Including both crossing edges gives at least seven steps, hence at least eight by evenness. The argument also holds if directions elsewhere change.

### Every smaller step between consecutive legal positions is possible

Hold the other blocks fixed. For the chosen route let $S$ be the starting values of the marks sent to $E$. A source with start $a$ may use $a$ or $a+1$ within the line. The [attachment test](SWITCHES.md#geometry-of-the-extra-attachment) says that $y$ is legal precisely when it is in range and $y+\#\{a\in S:a<y\}$ is odd. The source targets are uniquely determined by rank parity.

Take consecutive legal positions $y<z$.

- If $z=y+1$, legality forces $y\in S$. The source at $y$ and the far attachment exchange the two positions. All other targets have unchanged rank. The far mark stays put or moves two places, changing at most one far diagonal pair. This changes two or three pairs.
- If $z=y+2$, the intermediate position is illegal. Applying the parity test at each step shows that neither $y$ nor $y+1$ belongs to $S$. All source targets stay fixed. The diagonal pair $(y+1,y+2)$ on $E$ becomes $(y,y+1)$. The far mark moves two places, replacing one diagonal pair on $Y$. Together with the crossing this changes three pairs.

The symmetric difference of two perfect matchings is a disjoint union of even cycles of length at least four. A difference of four or six edges is therefore exactly one short flip.

### The other blocks do not create additional components

By the [ordinary block decomposition](previous/PENULTIMATE.md#1-which-lines-can-change), unrelated active even lines and their two odd neighbors can be changed independently. Other unmarked runs fill uniquely. On one ordinary even line, the two target positions $a<b$ have $a$ odd and $b$ even, with one slot assigned to each neighbor. Either assignment is valid by the [unique neighbor lemma](previous/PROOF.md).

Decrease $a$ by two at a time to 1, then decrease $b$ by two at a time to 2. Each step replaces a crossing, a diagonal pair on the even line and a diagonal pair on the corresponding odd line. At slots 1 and 2 the two assignments can be exchanged. A shorter neighbor keeps its mark at 1. A longer neighbor changes its mark between 1 and 3. At most one neighbor is longer. Thus this exchange changes two or three pairs. All these steps are short flips, so each ordinary block is connected. Together with uniqueness of the local filling at fixed route and attachment, this proves the rule.

## Reproduction

Run `python -B problems/a403080/verify_short_flips.py` from the repository root.

The first check builds perfect matchings directly on grid vertices. It chooses the least unused vertex and every possible legal partner. Each ordinary odd diagonal must have one crossing, which can only be at an odd position. Limiting it to at most one suffices because it cannot pair all its vertices internally. On the prescribed line the code excludes diagonal pairs touching marks and crossing edges touching unmarked positions. It then enumerates all simple four- and six-cycles of the candidate graph. Toggling a cycle is accepted exactly when the result is another member of the enumerated set. This independently reproduces the 6 × 6 split of 28 and 36 and the five components above.

A second check uses the local grid enumerator from [verify_prior_art.py](verify_prior_art.py) and adds the far line explicitly. It checks 429,343 pairs of attachment positions for fixed routes through prescribed line length 11. These checks support the proof. They do not address routes that can change.

**Follow-up.** On the 6 × 6 board with marks 1, 2, 3, leaving route 010 and returning joins attachments 1 and 4 in three flips. The [classification with changing directions](REACHABILITY.md) proves when this is possible and when even simultaneous changes fail.
