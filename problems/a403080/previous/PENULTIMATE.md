# Two fewer diagonal edges in OEIS A403080

For the $2n\times 2n$ grid in Dawid Ryłko's [OEIS A403080](https://oeis.org/A403080), allow horizontal and vertical edges, called **grid edges**, and diagonal edges from $(i,j)$ to $(i+1,j+1)$. Write $T(n,k)$ for the number of perfect matchings with $2k$ diagonal edges.

The [maximum-diagonal count](PROOF.md) of Aarush Vankadari and Neon gives

$$
M_n=T(n,n(n-1))=
\begin{cases}
(n!)^2 & \text{if }n\text{ is even},\\
(n-1)!(n+1)! & \text{if }n\text{ is odd}.
\end{cases}
$$

**Penultimate entry.** For $n\ge 2$, the number of perfect matchings with exactly two fewer diagonal edges than the maximum is

$$
\boxed{N_n=T(n,n(n-1)-1)=\frac{2n(n-1)(2n+5)}{9}M_n.}
$$

We prove a stronger result that counts matchings with prescribed grid-edge endpoints on one diagonal line.

## A uniform count for one exceptional line

Use **one-based** row and column indices and one-based positions along each line. The line $D_d$ consists of vertices with $j-i=d$. Position $t=\min(i,j)$ starts at the northwest end. Call a line odd or even according to its length $2n-|d|$.

Mark the endpoints of the grid edges. Each grid edge joins consecutive lines, one odd and one even. Diagonal edges pair consecutive unmarked vertices on the same line.

**Theorem.** Fix an odd line $X$ of length $2r-1$ and an integer $0\le h<r$. Prescribe exactly $2h+1$ marks on $X$ at positions

$$
1\le t_1<\cdots<t_{2h+1}\le 2r-1,\qquad t_i\equiv i\pmod 2.
$$

Require exactly one mark on each other odd line, leaving its position free. The number of such matchings is

$$
\boxed{\frac{4^h}{r}M_n.}
$$

In particular, the count is independent of the prescribed positions. For $h=1$, the theorem accounts for every matching counted by $N_n$ as $X$ and its three marks vary.

## Proof of the uniform count

### 1. Which lines can change?

The unmarked vertices on any line must form runs of even length. Each such run pairs uniquely, starting at its first vertex. Equivalently, the number of marks has the parity of the line length, and their positions in increasing order alternate odd, even, odd, and so on, starting with odd. This includes the empty set of marks on an even line.

In order of increasing $d$, the line lengths are

$$
1,2,\ldots,2n-1,2n,2n-1,\ldots,2,1.
$$

At each cut between consecutive lines, the number of crossing edges has the parity of the total number of vertices before the cut. The minimum counts given by parity are therefore $1,1,0,0$ repeated, ending in $1,1$. Call a cut **active** if its minimum is one. Each odd line has exactly one active cut.

These minima sum to $2n$. A maximum-diagonal matching has exactly $2n^2-2n(n-1)=2n$ grid edges, each crossing one cut. All cuts must therefore attain their minima. As in the [proof of the maximum](PROOF.md), two consecutive active cuts group three lines into a triple with odd, even, odd lengths. A single even line separates successive triples.

Each triple with middle line of length $2s$ contributes $s(s+1)$ choices. Its two middle marks are $2a-1,2b$ with $1\le a\le b\le s$, and we can assign them to the two odd lines in either order. Each middle mark has exactly one odd-positioned neighbor on the assigned line. Indeed, position $t$ on the shorter of two neighboring lines can reach $t$ and $t+1$ on the longer. In the reverse direction the candidates are $t-1,t$, and any out-of-range candidate on a shorter odd line is even.

If $r=1$, the prescription fixes the sole vertex on $X$ and holds in every maximum matching. Take $r\ge 2$ from now on. Let $E$ be the even line across the active cut of $X$, and $F$ its other even neighbor. Write

$$
|E|=2s,\qquad
\varepsilon=
\begin{cases}
+1 & \text{if }s=r,\\
-1 & \text{if }s=r-1.
\end{cases}
$$

Each odd line other than $X$ still has just one mark, so cut parity forces its grid edge across its active cut. Thus the odd line beyond $E$ sends one edge to $E$, and the odd line beyond $F$ sends none to $F$. All unaffected triples together contribute $M_n/[s(s+1)]$.

### 2. Split the prescribed marks between the two neighbors

Select an odd number of the prescribed marks, at positions $u_1<\cdots<u_m$, to send to $E$. The remaining even number go to $F$. These are precisely the splits allowed by cut parity.

Grid edges between two consecutive lines preserve order. The two candidates for each source are consecutive, so increasing the source position can never reverse the order of two targets. Equal targets would reuse a vertex.

On $F$, the required target positions alternate odd and even, starting odd and ending even. This selects one neighbor for each source. Consecutive targets have different parities, hence they are strictly increasing. If $F$ is shorter than $X$, only the first target could be $0$ and only the last could be $2r-1$. Their required parities rule out both. The empty list also gives one choice.

### 3. Insert the mark from the other side of the middle line

On $E$, each selected position $u_i$ can reach $u_i$ or $u_i+\varepsilon$, subject to the endpoints. There is one further mark $y$ on $E$ for the grid edge to the opposite odd line. Each $y$ has exactly one eligible neighbor there.

Suppose exactly $j$ of the $m$ targets from $X$ precede $y$, where $0\le j\le m$. This fixes the required parity of every target on $E$. Put

$$
u_0=0,\qquad u_{m+1}=2r,\qquad
A(t)=\lceil t/2\rceil,\qquad B(t)=\lfloor t/2\rfloor.
$$

The number of choices for $y$ in this slot is given by the following table.

| Slot | Longer $E$ ($\varepsilon=1$) | Shorter $E$ ($\varepsilon=-1$) |
| --- | --- | --- |
| Even $j$ | $A(u_{j+1})-A(u_j)$ | $B(u_{j+1})-B(u_j)$ |
| Odd $j$ | $B(u_{j+1})-B(u_j)$ | $A(u_{j+1})-A(u_j)$ |

For even $j$, count odd positions $y$ strictly between the two adjacent even targets. The even target for a source $u$ is $2A(u)$ on the longer line and $2B(u)$ on the shorter. For odd $j$, count even positions $y$ strictly between the adjacent odd targets. Those targets are $2B(u)+1$ on the longer line and $2A(u)-1$ on the shorter.

In the first slot the missing lower bound is $0$. In the last slot, since $m$ is odd, the missing upper bound is $2s+1$. The values of $u_0,u_{m+1}$ give exactly these bounds. On the shorter line, a target at $0$ could occur only if $u_1=1$ and $y$ comes first. That slot has $B(1)=0$ choices. A target at $2r-1$ could occur only if $u_m=2r-1$ and $y$ comes last. That slot has $r-A(2r-1)=0$ choices. Within each side of the insertion, consecutive targets have opposite parities and thus increase strictly. The bounds on $y$ ensure strict order across the insertion as well.

Write $p(t)=A(t)-B(t)$, which is one for odd $t$ and zero for even $t$. In the sum of the slot counts, the last upper bound contributes $r$. Each interior boundary $u_i$ contributes the difference of the two functions used in consecutive slots. The number of choices for this split is therefore

$$
r+\varepsilon\sum_{i=1}^{m}(-1)^{i-1}p(u_i).
$$

### 4. Sum over the splits

There are $2^{2h}=4^h$ odd subsets of the prescribed marks. Fix an interior prescribed mark and consider the subsets containing it. Toggling membership of the first and last prescribed marks together pairs these subsets. The rank of the fixed mark changes by one, so its signed contributions cancel.

Both end marks are odd. When selected, the first has rank one and the last has odd rank $m$. For $h\ge 1$, each belongs to half the odd subsets. For $h=0$, the sole mark contributes once. In either case the signed sum over all splits is $4^h$.

The local count is consequently $4^h(r+\varepsilon)$. Every choice fills the unmarked runs uniquely, and each matching determines its split and insertion. Multiplying by the unaffected factors and using $s(s+1)=r(r+\varepsilon)$ gives

$$
\frac{M_n}{s(s+1)}\cdot 4^h(r+\varepsilon)=\frac{4^h}{r}M_n.
$$

This proves the uniform count.

## Proof of the penultimate entry

A matching with $2n(n-1)-2$ diagonal edges has $2n+2$ grid edges. Each grid edge marks exactly one of the $2n$ odd lines. Each such line has an odd number of marks, so exactly one has three and the rest have one each.

On a line of length $2r-1$ with $r\ge 2$, every admissible triple is $2a-1,2b,2c-1$ with $1\le a\le b<c\le r$. Sending $(a,b,c)$ to $(a,b+1,c+1)$ gives a bijection with three-element subsets of $\lbrace 1,\ldots,r+1\rbrace$. The contribution from this particular line is consequently

$$
\binom{r+1}{3}\frac{4M_n}{r}=\frac{2(r^2-1)}{3}M_n.
$$

This expression also gives zero for $r=1$. Each odd length occurs twice, and the exceptional line is unique. Summing gives

$$
\frac{N_n}{M_n}
=\frac43\sum_{r=1}^n(r^2-1)
=\frac43\left(\frac{n(n+1)(2n+1)}6-n\right)
=\frac{2n(n-1)(2n+5)}9.
$$

For example, on the $6\times6$ board, $M_3=48$. Each line of length three contributes $96$ matchings, and each line of length five contributes $256$. Thus $N_3=2(96+256)=704$, in agreement with [row 3 of A403080](https://oeis.org/A403080).
