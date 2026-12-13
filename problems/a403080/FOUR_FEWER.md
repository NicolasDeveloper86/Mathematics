# Four fewer diagonal edges in OEIS A403080

*Research note, 13 December 2026. Written proof using the [two-line calculation](TWO_LINES.md). The [checker](verify.py) independently enumerates small boards. This extension has no complete Lean proof or claim of historical priority.*

## The result in plain language

A perfect matching of 36 dots uses 18 pairs. If a down-right diagonal pair scores one point, the three highest possible scores on the $6\times6$ board are 12, 10 and 8. There are respectively 48, 704 and **4,056** ways to attain them. The third number already appears in [Dawid Ryłko's data](https://oeis.org/A403080). Our question is how to calculate the third number for **any even side length of at least four**.

Mark every dot paired horizontally or vertically. Going from 12 points to 8 introduces four extra marks on the odd-length lines, counted together. There are only two ways to distribute them. One line gets all four, or two lines get two each. The second possibility is the one that makes this calculation different. Two lines can compete for the same neighboring dots.

## Statement

Use the board and notation of [the one-line proof](previous/PENULTIMATE.md). In particular $T(n,k)$ counts perfect matchings of the $2n\times2n$ board using exactly **$2k$** diagonal edges, and

$$
M_n=T(n,n(n-1))=(n-(n\bmod 2))!(n+(n\bmod 2))!.
$$

For $n\ge2$, set

$$
S_n=\frac{2n(n-1)(2n+5)}9,\qquad
C_n=\begin{cases}
\dfrac{(n-1)(n+2)(4n-23)}{180} & n\text{ odd},\\[5pt]
\dfrac{(n+1)(4n^3-5n^2+5n-2)}{12(n-1)} & n\text{ even}.
\end{cases}
$$

**Theorem.** The third entry from the end of row $n$ satisfies

$$
\boxed{
\frac{T(n,n(n-1)-2)}{M_n}
=\frac{S_n^2}{2}
-\frac{2n(n-1)(12n^3+42n^2+112n+187)}{675}
-\frac{(n-1)(n-2)(n+3)}{18}
+C_n.}
$$

The term $C_n$ comes from the two lines touching the main diagonal. Its dependence on parity reflects a change in which cuts must carry an odd number of edges.

## 1. Count the possibilities as if distinct lines were independent

There are $2n^2$ pairs. A matching at the stated level has $2n+4$ horizontal or vertical pairs. Each marks exactly one vertex on an odd-length line. Each of the $2n$ odd-length lines needs an odd number of marks. Hence either one has five or two have three, with exactly one mark elsewhere on the odd-length lines. These cases are disjoint and exhaustive.

A fixed line of length $2r-1$ has $\binom{r+h}{2h+1}$ admissible patterns of $2h+1$ marks. To see this, compress each pair of consecutive unmarked vertices in the unique filling to one symbol. Among the resulting $r+h$ symbols choose the marks. Each other symbol expands back to a pair. Thus the [one-line theorem](previous/PENULTIMATE.md#a-uniform-count-for-one-exceptional-line) gives weights relative to $M_n$ for three and five marks

$$
f(r)=\frac4r\binom{r+1}{3}=\frac{2(r^2-1)}3,\qquad
g(r)=\frac{16}r\binom{r+2}{5}=\frac{2(r^2-1)(r^2-4)}{15}.
$$

Impossible choices have weight zero. Every odd length occurs twice and $2\sum_{r=1}^n f(r)=S_n$. Counting each unordered pair of distinct lines once with the provisional product weight, and adding the single five-mark terms, gives

$$
B_n=\frac{S_n^2}{2}+\sum_{r=1}^n(2g(r)-f(r)^2)
=\frac{S_n^2}{2}-\frac{2n(n-1)(12n^3+42n^2+112n+187)}{675}.
$$

For the last equality the summand is $-4(r^2-1)(2r^2+7)/45$. The displayed polynomial for the sum vanishes at zero and its difference at $n$ and $n-1$ is this summand at $n$.

[Theorem 1](TWO_LINES.md#convention-and-results) establishes this product rule whenever the two prescribed lines have no even neighbor in common. It remains to correct exactly the pairs sharing one even line.

## 2. Each shared line away from the center

For a shared even line of length $2s<2n$, the two odd neighbor lengths are $2s-1$ and $2s+1$. The starting values from [Theorem 2](TWO_LINES.md#convention-and-results) have the form

$$
A=(2a-1,2b,2c-1),\quad 1\le a\le b<c\le s,
$$

$$
B=(2d-2,2e-1,2f-2),\quad 1\le d\le e<f\le s+1.
$$

Here the second list already includes the shift by $-1$. By parity there can be at most two common values. There are two precisely when the first two entries of $A$ equal the last two of $B$ or the last two of $A$ equal the first two of $B$. These cases are disjoint. Only then does the product weight $16/[s(s+1)]$ change, becoming $15/[s(s+1)]$.

In the first case $e=a,\ f=b+1$, leaving $1\le d\le a\le b<c\le s$. The strictly increasing tuple $(d,a+1,b+2,c+2)$ gives $\binom{s+2}{4}$ choices. Reversing both lists and replacing each start $u$ by $2s-u$ exchanges the two cases. Each $s<n$ occurs on both flanks. The total correction relative to $M_n$ is

$$
-4\sum_{s=1}^{n-1}\frac{\binom{s+2}{4}}{s(s+1)}
=-\frac16\sum_{s=1}^{n-1}(s-1)(s+2)
=-\frac{(n-1)(n-2)(n+3)}{18}.
$$

## 3. The shared main diagonal

Both neighbors have length $2n-1$. Take a triple on each, say $A=(a_1,a_2,a_3)$ and $B=(b_1,b_2,b_3)$, in actual one-based positions. In this section write $d_{ij}=[a_i=b_j]$ and

$$
e_+=d_{11}+d_{33}+d_{13}+d_{31},\quad
e_-=d_{11}+d_{33}-d_{13}-d_{31},\quad
L=d_{22}(d_{11}+d_{33}),\quad R=d_{11}d_{33}.
$$

There are $Z=\binom{n+1}{3}$ patterns on each side. The two sides are distinguished, so we sum over all $Z^2$ ordered choices.

By [Theorem 3](TWO_LINES.md#4-the-central-formula) a given pair contributes the following weight relative to $M_n$, where $x=n-1$.

$$
\begin{cases}
\dfrac{16+4e_+ + R-L-Rd_{22}}{n(n+1)} & n\text{ odd},\\[6pt]
\dfrac{16x^2+(2n-1)^2e_-+n^2R-x^2 L}{n^2x^2} & n\text{ even}.
\end{cases}
$$

Here is the expansion by the number of selected common values $|K|$ from that theorem.

- Zero gives a side factor of $4$ for odd $n$ and $4x$ for even $n$.
- One survives only when an endpoint of each triple is selected. Its side factor is $2$ for odd $n$. For even $n$ it is $2n-1$ at the first index and $-(2n-1)$ at the last. The selected value is odd, so its own sign is positive.
- Two leave a single free index on each side. Selecting both endpoints gives $R$ with positive sign. Selecting an endpoint and the middle gives $L$ with negative sign. The middle value can only match another middle value, forcing the endpoint to be on the same side of it in both triples. The side factors are one for odd $n$. For even $n$ they are $-n$ for the two endpoints and $x$ for an adjacent pair. In the first case the two minus signs multiply to give $+n^2R$.
- Three require identical triples. Their total sign is negative. There is no free index, so this contributes only for odd $n$.

To sum these expressions put

$$
P=\sum_{i=1}^n\binom{i}{2}^2=\frac{Z(3n^2-2)}{10},\qquad
Q=\sum_{i=1}^n\binom{i}{2}\binom{n+1-i}{2}
=\binom{n+2}{5}=\frac{Z(n^2-4)}{20},\qquad
H=\frac{n^2(n^2-1)}{12}.
$$

A triple starting at $2i-1$ has $\binom{n+1-i}{2}$ choices and one ending there has $\binom{i}{2}$. Thus the sums of $d_{11},d_{33}$ are each $P$ and those of $d_{13},d_{31}$ are each $Q$. The convolution for $Q$ counts a five-element subset of $\lbrace1,\ldots,n+2\rbrace$ by its middle element $i+1$.

For shared endpoints $2a-1,2c-1$, each middle has $c-a$ choices, so $\sum R=\sum_{a<c}(c-a)^2=H$. For a shared first and middle with middle $2b$ the count is $b(n-b)^2$. Summing over $b$ gives the same $H$, by grouping the previous sum according to $c-a=n-b$. Reflection gives $\sum L=2H$. Finally $\sum R d_{22}=Z$. The polynomial evaluations for $P$ and $H$ follow by summing powers, or by differencing in $n$.

The provisional product contribution was $16Z^2/n^2$. Subtracting it from the actual central sum gives

$$
\begin{cases}
\dfrac{8(P+Q)-H-Z-16Z^2/n}{n(n+1)} & n\text{ odd},\\[6pt]
\dfrac{2(2n-1)^2(P-Q)+(n^2-2(n-1)^2)H}{n^2(n-1)^2} & n\text{ even}.
\end{cases}
$$

Substituting $P,Q,H,Z$ yields exactly $C_n$. One can use $H=nZ/2$, $P-Q=n^2Z/4$ and $P+Q=(7n^2-8)Z/20$. Together with Sections 1 and 2 this proves the formula. The [Lean algebra check](CoefficientAlgebra.lean) verifies the finite sums and rational simplifications, starting from the counting argument above.

## 4. Small examples and the scope of the claim

At $n=2$ only the two length-three lines can contribute. The third entry is 36, the number of domino tilings of the $4\times4$ grid. At $n=3$ the two five-mark possibilities together contribute 512. The six unordered pairs of eligible lines contribute 3,544 more, for a total of 4,056.

For every $n\ge2$ the level exists. On the two length-three lines mark all three vertices. For $n=2$ use the preceding count, and for $n\ge3$ the lines have disjoint neighborhoods and the count is positive. The maximum, second-highest level and evenness of all scores follow from the [earlier work](previous/DiagonalGrid.lean). Thus this is the third-highest possible score. No formula for lower scores is assumed.
