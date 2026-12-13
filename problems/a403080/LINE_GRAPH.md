# An older theorem explains the local powers of two

*13 December 2026. Written reduction from the [one-line problem](SWITCHES.md) to a published theorem. The grid switch theorem has a Lean proof. This explanation via line graphs is separate and has only a written proof and finite checks.*

## What changes in the novelty assessment

For the 6 × 6 example with positions 1, 2, 3 marked on the line just below the center, the number of local completions depends on where the edge from the far side arrives.

| Attachment position | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Three prescribed marks | 4 | 2 | 2 | 4 | 0 | 4 |
| Just the first mark | 1 | 1 | 0 | 1 | 0 | 1 |

The two neighboring columns 2 and 3 together produce four choices. The other allowed columns already give four each. Each row has an additional common multiplier of four from the unaffected part of the board. This gives 64 complete matchings against 16.

There is an older explanation for the entries of the first row. The identification of these columns with the baseline, including the pairing of positions 2 and 3, is the step to compare with the literature.

## The published result

In a line graph $L(H)$, the vertices are the edges of $H$. Two vertices are adjacent exactly when the original edges share an endpoint.

For a finite connected simple graph $H$ with $v$ vertices, an even number $e$ of edges and maximum degree at most three, the number of perfect matchings of $L(H)$ is $2^{e-v+1}$. See [Dong, Yan and Zhang (2013), On the number of perfect matchings of line graphs](https://doi.org/10.1016/j.dam.2012.10.032). The exact version including degree-one vertices is stated in [Došlić and Podrug, Theorem 1, p. 12](https://www.grad.hr/crocodays/proc_ccd4/Doslic.pdf#page=4). We checked the published abstract and the accessible restatement. The following short proof supplies the part we use.

A matching of the line graph pairs edges sharing an endpoint. Point each edge of $H$ at the endpoint where it is paired. At every vertex the number pointing in is even. Conversely, with degree at most three, the only possibilities are zero or two incoming edges, so the orientations determine the pairs uniquely. Choose a spanning tree. Orient each edge outside it freely. Strip the tree from its leaves toward a root, orienting the remaining tree edge at each leaf to make its incoming count even. The root works automatically since the sum of incoming counts is $e$. There are $e-v+1$ free choices of bits. For multiple components apply the argument to each, with zero answers if a component has odd edge count. An isolated vertex contributes one possibility.

## How the grid becomes a line graph

Keep all the conditions of [the one-line theorem](previous/PENULTIMATE.md). On the distinguished line $X$ of length $2r-1$ let the marks be $t_1,\ldots,t_{2h+1}$. Call the active even neighbor $E$ and the other one $F$. Write $a=|E|$, $b=|F|$, and set $\delta=0$ if $a=2r$, $\delta=1$ if $a=2r-2$. Then $b$ is the other even length. A missing outer line is represented by length zero.

Fix the unrelated blocks and the position $y$ on $E$ of the extra attachment from the far side. The [earlier grid argument](previous/PENULTIMATE.md) forces its far endpoint, the unmarked runs on $X$ and the remaining far-side pairs. What is left is a local graph of potential matching edges.

Construct $H_y$ as follows.

1. Draw two paths with $a$ and $b$ edges. Number the vertices of each path from 0 and its edges from 1.
2. Remove edge $y$ of the first path. Keep both of its endpoints.
3. For each prescribed position $t$, insert a rung from vertex $t-\delta$ of the first path to vertex $t-1+\delta$ of the second.

Each remaining path edge represents one available position on $E$ or $F$. Each rung represents one prescribed mark. Consecutive path edges represent an allowed diagonal pair. The one or two path edges meeting a rung at each end give precisely the allowed targets of that mark, including at the boundaries. Distinct rungs have distinct endpoints on each path. Hence no two prescribed marks can pair with each other. These are exactly the required adjacencies. This proves that the local graph is $L(H_y)$. It also proves the degree bound on $H_y$.

## Fixed position and moving position

Put $\ell=t_1-\delta$ and $u=t_{2h+1}-\delta$. We have $e=a+b+2h$ and $v=a+b+2$.

- **Inside**, $\ell<y\le u$. The first and last rungs connect the two pieces of the cut path via the intact path. There is one connected component. The theorem gives $2^{2h-1}$ possibilities. This case requires $h\ge1$.
- **Left**, $y\le\ell$. A path of $y-1$ edges is detached. The count is $2^{2h}$ when $y$ is odd and zero otherwise.
- **Right**, $y>u$. A path of $a-y$ edges is detached. The count is $2^{2h}$ when $y$ is even and zero otherwise.

For the single-mark pattern $(t_1)$ the same construction gives one completion at each odd $y\le\ell$ and each even $y>\ell$. This includes the identity case $h=0$. Both endpoints of the long list of marks are odd, so $u-\ell$ is even. Pair the interior positions consecutively from the left. Each pair contains one even position, giving a single baseline completion, and two groups of $2^{2h-1}$ completions for the original pattern. Each allowed exterior position has $2^{2h}$ completions on its own. Thus every baseline completion gives $4^h$ possibilities. Restoring the other blocks and using the earlier single-mark count gives $4^h M_n/r$.

## Why this also bears on the explicit map

The older proof method gives almost the same coordinates as our switches. Point a rung toward the side to which its mark is sent.

- Inside, retain all surviving path edges and the first and last rungs as a spanning tree. The interior rung orientations are the $2h-1$ free bits. One more bit specifies the member of the paired positions.
- On the left, retain all surviving path edges and only the last rung as a spanning forest. This leaves the first direction free in addition to the interior ones.
- On the right, retain only the first rung with the surviving path edges. This leaves the last direction free along with the interior ones.

These are the coordinates of [the explicit map](Switches.lean). The forced directions agree by uniqueness. The actual enumeration theorem is older. Its application to this particular strip, the pairing of positions for different graphs $H_y$, and the placement back in the original board are the parts for which this review found no exact earlier account. This is a short route from existing mathematics, so the claim of novelty should be modest.

**Limit of the reduction.** In [the two-line problem](TWO_LINES.md), a shared starting position can put two rungs at the same internal path vertex. Its degree can then be four. Moreover the two rungs would be adjacent in a line graph even though the two marks cannot pair across the intervening line. The simple degree-three theorem alone does not supply that interaction formula.

## Checks

Run `python -B problems/a403080/verify_prior_art.py`. The local check compares the component formula on the two-path graph with independent matching enumeration on grid vertices after removing the attachment. It tests every admissible pattern through line length 11, each possible longer or shorter active side of positive length and every attachment position, including positions with zero completions. All 4,552 cases agree. The script also checks the sum over attachments. The reduction above proves the result for arbitrary size.
