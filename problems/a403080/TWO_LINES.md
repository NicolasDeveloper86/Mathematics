# Prescribing marks on two diagonal lines

*Research note, 13 December 2026. Written proof. The earlier Lean formalization covers the one-line input. This extension has separate [numerical checks](verify.py). Historical priority is open.*

## What changes

On a $6\times6$ grid, the two lines immediately beside the main diagonal each have five vertices. Prescribe three marks on each. With the first pattern fixed at $(1,2,3)$, changing the second from $(1,2,3)$ to $(1,2,5)$ changes the number of perfect matchings from **88 to 76**. On either line alone, both patterns give 64 when every other odd-length line has a single mark.

The shared even line is where the two prescriptions interact. Away from the main diagonal, isolated coincidences have no effect. Two coincidences consecutive in both lists can change the count by the factor $15/16$. Around the main diagonal the rule differs, since both neighbors have the same length.

## Convention and results

Use the [one-line proof](previous/PENULTIMATE.md) and its [maximum-count input](previous/PROOF.md). On a $2n\times2n$ board of vertices, $n\ge1$, a perfect matching pairs all vertices exactly once. Allow horizontal, vertical and down-right diagonal nearest neighbors. The line $D_d$ has constant column minus row $d$ and length $2n-|d|$. Number positions from one at the northwest end. Mark both ends of each horizontal or vertical edge. Every unmarked run must have even length and then fills uniquely.

On two distinct odd-length lines $X=A,B$ of lengths $2r_X-1$, fix admissible increasing lists $t_{X,i}$ of exactly $2h_X+1$ marked positions, so $t_{X,i}\equiv i\pmod 2$ and $0\le h_X<r_X$. On every other odd-length line require one mark at a free position. Write $M_n=(n-(n\bmod 2))!(n+(n\bmod 2))!$ for the number attaining the maximum number of diagonal edges. Set

$$
B_0=\frac{M_n\,4^{h_A+h_B}}{r_A r_B}.
$$

**Theorem 1.** If the two prescribed lines have no common even neighbor, the count is $B_0$. More generally, for any family with pairwise disjoint sets of even neighbors it is $M_n\prod_X(4^{h_X}/r_X)$.

**Theorem 2.** Suppose the lines share an even line $E$ of length $2s<2n$. Name the shorter prescribed line $A$, so $r_A=s$ and $r_B=s+1$. Form two lists of starting values

$$
u_{A,i}=t_{A,i},\qquad u_{B,j}=t_{B,j}-1.
$$

Build a graph $G$ on the common values. Join two values if they are consecutive **in each full list**, even if their numerical difference exceeds one. Then the count is

$$
\boxed{B_0 \sum_{J\text{ a matching of }G}(-1/16)^{|J|}}.
$$

Here a matching of $G$ is any set of vertex-disjoint edges, including the empty set. Each connected component is a path. Its factor for $\ell$ vertices is $F_0=F_1=1$ and $F_\ell=F_{\ell-1}-F_{\ell-2}/16$, by considering whether the final edge is used. For example, with the length-three and length-five lines on one side of the $6\times6$ grid, $(1,2,3)$ and $(1,2,3)$ give common values $1,2$, hence $128\cdot15/16=120$. Replacing the second list by $(1,2,5)$ leaves only $1$ common, giving 128.

**Theorem 3.** If $E$ is the main diagonal, use the finite sum in Section 4 below. It applies to all admissible sizes, including singletons.

## 1. Localization

For a cut between consecutive diagonals, the number of crossing edges has the parity of the number of vertices before the cut. Call an odd cut active. The crossing parities repeat $1,1,0,0$ and end with $1,1$. Each odd-length line has exactly one active cut. Each even line has either two active cuts or none, and will be called active or inactive accordingly. Every unprescribed odd line sends its sole mark across its active cut. In the maximum case each active even line of length $2v$ and its two odd neighbors contribute $v(v+1)$, independently, by [Section 1 of the one-line proof](previous/PENULTIMATE.md#1-which-lines-can-change).

Prescribing a line can consequently affect only its even neighbors (one at the boundary, two elsewhere) and the free single marks sent into them. A single free mark goes to only one even neighbor, so it cannot couple two disjoint neighborhoods. Disjoint neighborhoods replace distinct maximum-case factors by the one-line counts, with multiplicative ratios $4^{h_X}/r_X$. This proves Theorem 1, including the case of several lines.

Now let $E$ be shared. On side $X$ let $P_X$ be the set of indices sent **away** from $E$. All remaining indices go to $E$. Write $D$ for the product of the maximum-case factors removed. The unchanged factors give $M_n/D$.

- If $E$ is active, $D=s(s+1)$ and each $P_X$ has even size. The outside weight $W_X(P_X)$ is one. Indeed the other even neighbor receives only these marks and fills uniquely as in [Section 2](previous/PENULTIMATE.md#2-split-the-prescribed-marks-between-the-two-neighbors). At a missing neighbor the line has length one and the only even subset is empty.
- If $E$ is inactive, each $P_X$ has odd size. Let $\varepsilon_X=1$ if the other even neighbor is longer than $X$, and $-1$ if shorter. Then $D=\prod_X r_X(r_X+\varepsilon_X)$. Each outside neighbor also receives a single free mark from its far side. The insertion count from [Section 3](previous/PENULTIMATE.md#3-insert-the-mark-from-the-other-side-of-the-middle-line) gives

$$
W_X(P_X)=r_X+\varepsilon_X
\sum_{\substack{p\in P_X\\p\text{ odd}}}(-1)^{|\lbrace q\in P_X:q<p\rbrace|}.
$$

This uses $t_{X,p}\equiv p\bmod 2$. The two outside choices are independent. The missing part of the count is exactly the number of ways to fill $E$.

## 2. Coincident starting values and cancellation

A source sent to $E$ has candidates $u,u+1$ within $1,\ldots,2s$. Use $u=t$ for a shorter source line and $u=t-1$ for a longer one. Sort sources by $u$. Distinct starting values force their targets to have the same order, since sharing a target is forbidden. The target of rank $j$ must have parity $j$. This forces a unique candidate for each untied source. Rank one is odd and the last rank is even, excluding $0$ and $2s+1$ at the boundaries. Targets at consecutive ranks with distinct starts cannot coincide because they have opposite parity.

A repeated $u$ occurs at most twice, once from each side. If the first rank of the pair is $j$, there are two assignments when $u\equiv j\bmod 2$ and zero otherwise. The repeated value lies in $1,\ldots,2s-1$. Thus the number of fillings is the product of $1+(-1)^{u+j}$ over the repeated starts, since the remaining runs fill uniquely.

Expand this product. Let $K$ be the subset of common starts at which we take the signed term. Those sources on both sides must go to $E$. On side $X$ let $K_X$ be the corresponding indices and $L_X$ the remaining, free indices. In particular $P_X\subseteq L_X$. For $u\in K$ at indices $i_A,i_B$, the first rank is

$$
j=i_A+i_B-1-\sum_{X=A,B}|\lbrace p\in P_X:p<i_X\rbrace|.
$$

With the subscript suppressed on one side, define

$$
c_p=(-1)^{|\lbrace k\in K_X:k>p\rbrace|},\qquad
S_X(K)=\sum_{\substack{P\subseteq L_X\\ |P|\text{ of required parity}}}
W_X(P)\prod_{p\in P}c_p.
$$

The full count is therefore

$$
\frac{M_n}{D}\sum_K S_A(K)S_B(K)
\prod_{u\in K} (-1)^{u+i_A(u)+i_B(u)-1}.
\tag{1}
$$

**Cancellation lemma.** If two successive free indices have different signs $c_p$, the side sum vanishes. Indeed an odd number of selected indices lies between them, so these two free indices have the same index parity. Toggle membership of both in $P$. Its size keeps its parity, and the product of signs reverses. The weight is unchanged. In the nonconstant part of $W$, when exactly one is present it moves to a same-parity index with the same rank. When both are present their contributions cancel or both are zero. Later ranks change by an even number. This is a fixed-point-free involution.

Consequently each internal run of selected indices must have even length. When there are $f>0$ free indices and their signs are all equal, there are $2^{f-1}$ subsets of each required parity. For the inactive case the mean of the alternating sum in $W$ over odd subsets equals half the number of odd endpoints of the free list, counting a sole endpoint twice. To see this, for each selected interior index toggle the first and last free indices. Its rank changes parity, so its contributions cancel. When $f>1$ each endpoint occurs half the time, always at an odd rank when present. For $f=1$ the only odd subset contains that index.

## 3. Reduction to paths away from the center

Here $i_A(u)$ and $i_B(u)$ have opposite parity. We show that for any nonzero summand of (1), the initial and terminal selected runs are even too.

If every index of one list is selected, the first and last selected indices there are odd. On the other list both are even, so all its selected runs are internal and even, contradicting the odd size of $K$. Thus both free lists are nonempty.

Within each run pair successive selected indices, leaving the first index unpaired for an odd initial run and the last index unpaired for an odd terminal run. At most one side can have an odd initial run, since the first selected value would otherwise be at index one on both sides. Suppose side $A$ has one, interchanging side names for this argument if needed. In the ordered list of $m=|K|$ common selections, side $B$ then pairs ranks $(1,2),(3,4),\ldots$ and side $A$ pairs $(2,3),(4,5),\ldots$ wherever they fit. Every neighboring pair is thus consecutive on at least one side. Indices alternate parity on both sides, beginning odd on $A$ and even on $B$.

For even $m$ the unpaired terminal index would be on $A$, and for odd $m$ it would be on $B$. In both cases this last index would be even, impossible at the end of an odd list. Thus both initial runs are even. Odd $m$ would now force the last index of both lists to be selected, also impossible. This proves the claim.

All free signs are now positive and both free endpoints on each side have odd index. The side sums are $2^{f-1}$ for active $E$ and $(r_X+\varepsilon_X)2^{f-1}$ for inactive $E$. Here $f=2h_X+1-m$. Dividing by the outside factors leaves $B_0\,4^{-m}$. Each selected value has sign $(-1)^u$ in (1).

Pair the first two elements of $K$, then the next two, and so on. They are consecutive in both lists and each pair has opposite starting parities. Conversely the endpoints of any matching of $G$ have even runs on both sides, and this pairing recovers the matching uniquely. Each pair therefore supplies the factor $-1/16$. This proves Theorem 2.

## 4. The central formula

Now $s=n$ and both lists have $u=t$. A common value has indices of equal parity, giving sign $(-1)^{u+1}$. The central even line is active for odd $n$ and inactive for even $n$, by the cut parities. Thus

$$
\boxed{\frac{M_n}{D}\sum_{K\subseteq U_A\cap U_B}
(-1)^{\sum_{u\in K}(u+1)} S_A(K)S_B(K)},\qquad
D=\begin{cases}n(n+1)& n\text{ odd},\\ n^2(n-1)^2& n\text{ even}.\end{cases}
$$

Here $U_X$ is the prescribed set on side $X$. The following evaluation of $S_X$ completes Theorem 3.

- If $L_X$ is empty, only $P=\varnothing$ is available. Its weight is one for odd $n$, and it is disallowed for even $n$, giving zero.
- If any internal selected run is odd, the cancellation lemma gives zero.
- Otherwise let $p,q\in\lbrace 0,1\rbrace$ be the initial and terminal selected run lengths modulo two, including zero for an absent run. For $f=|L_X|>0$ the value is

$$
 S_X(K)=2^{f-1}
 \begin{cases}
 1 & n\text{ odd},\\
 (-1)^q\left(n-1+\dfrac{p+q}{2}\right)& n\text{ even}.
 \end{cases}
$$

Indeed all free signs equal $(-1)^q$. For odd $n$ only even subsets occur and their sign product is positive. For even $n$ only odd subsets occur and the other even neighbor is shorter. The free endpoints have odd index precisely when $p=0$ and $q=0$, respectively, so the endpoint mean in Section 2 gives the formula.

One can evaluate the sum with a bounded number of states in a single scan of the merged lists. At a common value, either select it on both sides or leave it free on both. At a value in one list only it must be free there. Track the parity of the current selected run on each side, together with the initial parity or a flag for no free index yet. On hitting a free index, record the initial parity if needed, otherwise reject an odd internal run and multiply by two. Reset the run after each free index. A selection contributes its sign and toggles both run parities. Sum equal states and apply the remaining endpoint factors at the end.

The [next note](FOUR_FEWER.md) uses only the three-mark cases of these theorems to count the entire third-highest level.
