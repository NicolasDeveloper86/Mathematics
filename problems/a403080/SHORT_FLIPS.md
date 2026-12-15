# When prescribed marks block small moves

*13 December 2026. Written proof and [direct enumeration](verify_prior_art.py). This comparison was developed during the prior-art review. It has not been formalized in Lean. Historical priority is open.*

## An example that separates the questions

On the $6\times6$ board, take the five-dot diagonal immediately below the main diagonal. Prescribe marks at **1, 2, 5**. Every other odd-length diagonal has one freely located mark. There are 64 matchings.

A small move replaces the alternating edges of a cycle of length four or six by its other edges. This changes two or three pairs. Insist that the marks obey the prescription after every move. Direct enumeration gives exactly two connected groups.

| Where mark 5 goes | Matchings reachable within the group |
| --- | ---: |
| Away from the main diagonal | 28 |
| Toward the main diagonal | 36 |

The [switch construction](SWITCHES.md) can cross this separation. Hold the outside fixed and put the single-mark attachment at 1. Changing the settings from 01 to 11 changes the directions from 100 to 111 and leaves the attachment at 1. Here 1 in a direction word means toward the main diagonal. These two boards differ on ten edges, counting edges removed and added together.

[Hartarsky, Lichev and Toninelli, Theorem 8](https://ems.press/content/serial-article-files/48377#page=7) prove that the same small moves connect **all unrestricted matchings** of the rectangular triangular grid. Reflect one coordinate if the direction of the diagonal in the lattice convention is reversed. The extra condition on marks is essential. Their theorem still supplies an unrestricted path between our two boards. Any such path must leave the prescription.

## Why the gap matters

Use the [one-line conventions](SWITCHES.md). Write $E$ for the even neighbor across the active cut, $F$ for the other neighbor, and $X$ for the line on which the complete list of marked positions is fixed. A direction bit is 1 for a mark routed to $E$ and 0 for one routed to $F$.

**Gap bound.** Let $q<p$ be consecutive prescribed positions with $g=p-q$. If one alternating cycle flip changes the parity of the number sent to $E$ at or before $q$, the cycle has length at least $2g+2$.

A cycle crosses the cut separating $X$ from $E$ an even number of times. At a mark that changes direction exactly one crossing edge belongs to that cycle. At a mark still sent to $E$ there are zero or two. No unmarked vertex on $X$ crosses in either matching. Hence an even number of marks change direction. If the prefix parity changes, at least one changed mark lies on each side of the gap.

Those two vertices differ by $(d,d)$ in grid coordinates with $d\ge g$. Any path between them takes at least $d$ steps. Equality would use the down-right diagonal at every step. This cannot happen on either arc of the flipped cycle, since both matchings pair these endpoints off the line. Both arcs therefore have length at least $d+1$, proving the bound. This part needs only the fixed marks on $X$.

**Consequence for short moves.** The admissible marks split into $c$ runs of consecutive integers. Gaps between runs have odd size at least 3. Each run's parity of directions toward $E$ is invariant under flips of length four or six. All $2^{c-1}$ choices consistent with odd total are attained. This gives a lower bound on the number of connected components.

To check attainment, if $c=1$ there is a matching by the one-line theorem. Otherwise realize each target parity vector by a direction word of odd weight. For longer $E$, choose attachment $y=1$. For shorter $E$, let $y$ be the first positive position whose corresponding mark is absent or is sent to $F$. A gap makes $y\le |E|=2r-2$. Exactly $y-1$ selected positions have starting value $t-1<y$. In both cases the [attachment criterion](SWITCHES.md#geometry-of-the-extra-attachment) gives a matching. No connectivity within a parity class is assumed.

## The bound can be met

Suppose $E$ is longer than $X$, so $|X|=2r-1$, $|E|=2r$, and $|F|=2r-2$. Let $q=t_j$ and $p=t_{j+1}$. Compare the matching that sends only $q$ to $E$ with the one that sends only $p$ there. Keep the other blocks fixed. Take $y=1$ if $j$ is odd and $y=2r$ if $j$ is even. Both attachments are valid by the parity test.

In the first matching $q$ goes to $E_{q+1}$ and $p$ to $F_{p-1}$. In the second, $p$ goes to $E_p$ and $q$ to $F_q$. Indeed, the single target on $E$ from $X$ must be even when $y=1$ and odd when $y=2r$. On $F$ the substituted source has rank $j$ and its target has parity $j$. Other sources on $F$ keep their rank and target. There is no intervening source between the two positions on either line.

The difference is one cycle. Its two arcs from $X_q$ to $X_p$ run along $E$ from $q+1$ to $p$ and along $F$ from $q$ to $p-1$, with crossing edges at both ends. The intermediate diagonal edges alternate because each interval has opposite endpoints occupied in the two matchings. Edges elsewhere agree by unique filling. Each arc has length $g+1$, including when $g=1$ and it has no diagonal step. The minimum for **a single flip changing this parity somewhere in the family** is therefore exactly $2g+2$ for longer $E$.

For $q=2,p=5$ the minimum is 8. Take $y=6$ and routes 010 and 001. This is a different pair of boards from the ten-edge example above. More generally, for odd $n\ge3$ take $X=D_{-1}$ and positions $(1,2,2n-1)$. Its active neighbor is the main diagonal. Changing the last direction requires a flip of at least $4n-4$ edges somewhere along the path, and the construction attains that size. Thus confinement to four diagonals is compatible with an unbounded number of edges changing.

## A limit of this invariant

**Counterexample to one component per parity vector.** On a $10\times10$ board use $D_{-1}$ and $(1,4,7)$. Every run is a singleton, so the word 010 must stay fixed under short flips. For this word the attachment test permits $y=1,3,6,8,10$. A move crossing from $y\le3$ to $y\ge6$ would change the target of mark 4 from 4 to 5, change the far crossing edge, change the set of diagonal pairs on $E$, and change the set of diagonal pairs on the far odd line. The last change follows because the far mark moves from at most 3 to at least 5. These are four distinct old edges lost, so a cycle of length at most six cannot make this move. Both regions are attained by the attachment criterion. The two-region argument is a written proof.

Parity obstructions in dimer dynamics have precedents, including [Ioselevich, Ivanov and Feigel’man, §III](https://arxiv.org/pdf/cond-mat/0206451#page=4). The comparison here concerns a specific imposed pattern and the explicit distance bound. No priority claim is made.

## Reproduction and follow-up

Run `python -B problems/a403080/verify_prior_art.py` at the project root. For the short-move checks the program builds every matching on sides 4 and 6, groups by the complete one-line prescription and compares every pair within each group. Two distinct perfect matchings differ in disjoint alternating cycles. Four or six changed edges necessarily form one cycle. The search therefore checks every allowed adjacency at these sizes. The general gap proof does not depend on that computation.

**Follow-up.** The [fixed-route rule](ATTACHMENTS.md) describes exactly which attachments are connected when the route stays fixed. It gives the five components for $(1,4,7)$. The [complete rule](REACHABILITY.md) allows changes of route and proves exactly when a detour reconnects separated intervals.
