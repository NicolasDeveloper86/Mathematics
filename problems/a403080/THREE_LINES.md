# Why 165 becomes 164

*13 December 2026. A counterexample, a way to repair the calculation, and a question for further work.*

On the $6\times 6$ board use the [same coordinates](TWO_LINES.md#convention-and-results). Set $A=D_{-3}, B=D_{-1}, C=D_1$. A fixed pattern means exactly positions $1,2,3$ are marked. A single mark may be anywhere. Prescribe the fixed pattern on $B$ throughout. Every odd line outside $A,B,C$ has one mark.

Let $N_B,N_{AB},N_{BC},N_{ABC}$ count the matchings with the indicated patterns fixed, leaving a single mark on each other odd line. A tempting guess is that the effects of changing $A$ and $C$ multiply once the pattern on $B$ is known. It predicts

$$
N_{ABC}\overset{?}{=}\frac{N_{AB}N_{BC}}{N_B}
=\frac{120\cdot88}{64}=165.
$$

**The actual count is 164.** The middle line still has choices about which way to send its marks.

## What information restores the product rule?

Cut the board at the odd line $B$. Let $R$ be the set of its marked positions paired into the even line on the $C$ side, here the main diagonal. The other marks on $B$ pair toward $A$. The following are direct counts from [all 56,568 complete boards](witness.py). The columns partition each row.

| Fixed patterns | $R=(1)$ | $R=(2)$ | $R=(3)$ | $R=(1,2,3)$ | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| $B$ | 16 | 12 | 16 | 20 | 64 |
| $A,B$ | 48 | 24 | 8 | 40 | 120 |
| $B,C$ | 24 | 16 | 24 | 24 | 88 |
| $A,B,C$ | 72 | 32 | 12 | 48 | **164** |

The product rule works in each column. For example, $48\cdot24/16=72$. Adding the four answers gives $72+32+12+48=164$.

**Gluing lemma.** On any board of this type, fix an admissible marked set on an interior odd line $B$ and a route $R$ for those marks. For any separate restrictions on the two sides,

$$
N_{ABC}(R)N_B(R)=N_{AB}(R)N_{BC}(R).
$$

**Proof.** The unmarked runs of $B$ pair uniquely. Give each marked vertex of $B$ to its specified side and require its partner to be in the adjacent line there. No edge now joins the two subproblems. Each pair of side completions makes exactly one complete board and can be recovered by restriction. If $l_0,l_1$ count the left completions under the two choices of left condition and $r_0,r_1$ the right completions, the four numbers are $l_0r_0,l_1r_0,l_0r_1,l_1r_1$. Multiplication proves the identity, even if some counts vanish. Division is valid only in columns with positive baseline count.

Thus a product of totals loses information that survives in the separate columns. The $6\times6$ board is the smallest even square with three odd lines each capable of holding three marks.

## Next target

Count $T(n,n(n-1)-3)$ for $n\ge3$. Six extra marks on odd lines can be distributed as one line with seven marks, one with five plus one with three, or three lines with three each. The first case uses the one-line theorem and the second uses the two-line theorem. The difficult remaining sum involves three consecutive triples. For three marks the middle line has four possible routes by cut parity. Can one sum over the positions while keeping just those four route counts? The table above is a regression test for that reduction.
