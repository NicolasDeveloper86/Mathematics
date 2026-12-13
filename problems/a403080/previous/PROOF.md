# Proof of the OEIS A403080 Maximum-Diagonal Matching Conjecture

- **Source:** Dawid Ryłko, [OEIS A403080](https://oeis.org/A403080) (December 2, 2026).
- **Theorem:** Let $G_n$ be the $2n \times 2n$ grid graph on vertex set $V_n = \{0, 1, \dots, 2n-1\}^2$ with grid edges $(i, j) \sim (i+1, j)$, $(i, j) \sim (i, j+1)$ and diagonal edges $(i, j) \sim (i+1, j+1)$. Let $T(n, k)$ be the number of perfect matchings of $G_n$ using exactly $2k$ diagonal edges ($0 \le k \le n(n-1)$). Then for every integer $n \ge 1$,
  $$T(n, n(n-1)) = \begin{cases} (n!)^2 & \text{if } n \text{ is even}, \\ (n-1)!(n+1)! & \text{if } n \text{ is odd}. \end{cases}$$

---

## 1. Diagonal Decomposition and Forced Parity

Partition the vertex set $V_n$ into $4n - 1$ diagonals indexed by $d = j - i \in \{-(2n-1), \dots, 2n-1\}$:
$$D_d := \{(i, j) \in V_n : j - i = d\}.$$
Each diagonal $D_d$ has cardinality $|D_d| = 2n - |d|$ and forms an induced path under diagonal edges, ordered by the diagonal offset $t = \min(i, j) \in \{0, 1, \dots, 2n - |d| - 1\}$:
$$v_d(t) := \big(t + \max(0, -d),\; t + \max(0, d)\big).$$
Call $D_d$ an **odd diagonal** when $d$ is odd (so $|D_d| = 2n - |d|$ is odd) and an **even diagonal** when $d$ is even (so $|D_d| = 2n - |d|$ is even). There are $2n$ odd diagonals and $2n - 1$ even diagonals.

Every diagonal edge connects two consecutive vertices $v_d(t), v_d(t+1)$ within the same diagonal $D_d$. Every grid edge changes $j - i$ by $\pm 1$, so it connects a vertex of an odd diagonal $D_d$ to a vertex of an adjacent even diagonal $D_{d \pm 1}$.

Let $M$ be any perfect matching of $G_n$ containing $2n(n-1)$ diagonal edges. Since $|V_n| = 4n^2$, $M$ has $2n^2$ edges in total and therefore uses exactly
$$2n^2 - 2n(n-1) = 2n$$
grid edges.

**Lemma 1 (One Grid Edge per Odd Diagonal).** Every odd diagonal $D_d$ ($d \in \{\pm 1, \pm 3, \dots, \pm(2n-1)\}$) is incident to **exactly one** grid edge of $M$.

*Proof.* Because every diagonal edge matches two vertices within the same diagonal and $|D_d|$ is odd, at least one vertex of $D_d$ must be matched by a grid edge. Each grid edge is incident to exactly one odd diagonal, and $M$ has only $2n$ grid edges across all $2n$ odd diagonals. Hence every odd diagonal receives exactly one grid edge. $\square$

---

## 2. Path-Matching Criterion and Factorization into Independent Pairs

Given a finite path $P_L$ on vertices $0, 1, \dots, L-1$ and a subset $R \subseteq \{0, \dots, L-1\}$ of vertices removed (matched by grid edges), the remaining graph $P_L \setminus R$ admits a perfect matching by path (diagonal) edges if and only if every connected component of $P_L \setminus R$ has even cardinality; whenever such a matching exists, it is **unique**.

Applying this criterion to each diagonal $D_d$ immediately gives:

1. **Odd diagonal $D_d$ ($|D_d|$ odd, $|R| = 1$):** Removing a single vertex $v_d(t)$ leaves components of sizes $t$ and $|D_d| - 1 - t$, both even if and only if $t$ is **even**. We call $v_d(t)$ with $t$ even an **allowed vertex** of $D_d$.
2. **Even diagonal $D_e$ ($|D_e| = 2k$ even, $|R| \le 2$):** Since $|D_e| - |R|$ must be even, $|R| \in \{0, 2\}$.
   - If $|R| = 0$, the diagonal matching on $D_e$ is unique.
   - If $|R| = 2$, write $R = \{v_e(x), v_e(y)\}$ with $0 \le x < y \le 2k-1$. The three residual components have lengths $x$, $y - x - 1$, and $2k - 1 - y$, which are all even if and only if **$x$ is even and $y$ is odd**.

**Lemma 2 (Forced Pairing of Adjacent Odd Diagonals).** List the $2n$ odd diagonals in increasing order $d_1 < d_2 < \dots < d_{2n}$ (where $d_m = -(2n-1) + 2(m-1)$), interleaved with the $2n-1$ even diagonals $e_m = d_m + 1$ ($1 \le m \le 2n-1$). In every maximum-diagonal perfect matching $M$:
- For every $r \in \{1, 2, \dots, n\}$, the odd diagonal $D_{d_{2r-1}}$ sends its unique grid edge to $D_{e_{2r-1}}$, and $D_{d_{2r}}$ also sends its unique grid edge to $D_{e_{2r-1}}$.
- Every remaining even diagonal $D_{e_{2r}}$ ($1 \le r \le n-1$) receives zero grid edges.

*Proof.* Each even diagonal $D_{e_m}$ can receive grid edges only from $D_{d_m}$ and $D_{d_{m+1}}$, so it receives at most $2$ grid edges; by the parity criterion above, it must receive either $0$ or $2$. We induct on $r = 1, \dots, n$.
- For $r = 1$, $D_{d_1}$ has no adjacent even diagonal to its left, so its unique grid edge goes right to $D_{e_1}$. Since $D_{e_1}$ now has $1$ incident grid edge from the left, parity forces $D_{d_2}$ to send its unique grid edge left to $D_{e_1}$.
- For $r > 1$, by induction $D_{d_{2r-2}}$ already sent its unique grid edge left to $D_{e_{2r-3}}$, so $D_{e_{2r-2}}$ receives $0$ edges from the left. Parity forces $D_{e_{2r-2}}$ to receive $0$ edges from the right as well, so $D_{d_{2r-1}}$ must send its unique grid edge right to $D_{e_{2r-1}}$. Then $D_{e_{2r-1}}$ receives $1$ edge from the left, forcing $D_{d_{2r}}$ to send its unique grid edge left to $D_{e_{2r-1}}$. $\square$

Call the $n$ even diagonals $D_{e_{2r-1}}$ ($r = 1, \dots, n$), with indices
$$e_{2r-1} = -(2n-2) + 4(r-1),$$
the **active even diagonals**. Because the diagonal matchings on all $4n - 1$ diagonals are uniquely determined by the grid edges and the $n$ triples $(D_{e-1}, D_e, D_{e+1})$ for active $e = e_{2r-1}$ are vertex-disjoint, the choices of grid-edge pairs on the $n$ active even diagonals are **completely independent**.

---

## 3. Exact Count per Active Even Diagonal

**Lemma 3 (Unique Allowed Neighbor Lemma).** Let $e \in \{-(2n-2), \dots, 2n-2\}$ be an even integer and let $2k = |D_e| = 2n - |e|$. Every vertex $v_e(t) \in D_e$ ($0 \le t \le 2k-1$) has **exact degree $1$** to the set of allowed (even-offset) vertices of $D_{e-1}$, and **exact degree $1$** to the set of allowed vertices of $D_{e+1}$.

*Proof.* We check three cases according to the sign of $e$.

1. **Case $e < 0$:** Write $e = -2c$ with $1 \le c \le n-1$, so $k = n - c$ and $v_e(t) = (2c + t, t)$ for $0 \le t \le 2k-1$.
   - *Neighbors in $D_{e-1} = D_{-(2c+1)}$:* The allowed vertices of $D_{e-1}$ are $u_q = (2c + 1 + 2q, 2q)$ for $0 \le q \le k-1$ (even second coordinate). The grid neighbors of $v_e(t)$ with $j - i = e - 1$ are $(2c + t + 1, t)$ and $(2c + t, t - 1)$.
     - If $t = 2q$ is even, $(2c + 2q + 1, 2q) = u_q$ is allowed, whereas $(2c + 2q, 2q - 1)$ either lies outside $V_n$ ($q = 0$) or has odd offset $2q - 1$.
     - If $t = 2q + 1$ is odd, $(2c + 2q + 2, 2q + 1)$ either lies outside $V_n$ ($q = k-1$) or has odd offset $2q + 1$, whereas $(2c + 2q + 1, 2q) = u_q$ is allowed.
     Thus $v_e(t)$ has the unique allowed neighbor $u_{\lfloor t/2 \rfloor}$ in $D_{e-1}$.
   - *Neighbors in $D_{e+1} = D_{-(2c-1)}$:* Since $c \ge 1$, $e + 1 < 0$, so the allowed vertices of $D_{e+1}$ are $w_q = (2c - 1 + 2q, 2q)$ for $0 \le q \le k$. The grid neighbors of $v_e(t)$ with $j - i = e + 1$ are $(2c + t - 1, t)$ and $(2c + t, t + 1)$.
     - If $t = 2q$ is even, $(2c + 2q - 1, 2q) = w_q$ ($0 \le q \le k-1$) is allowed, whereas $(2c + 2q, 2q + 1)$ has odd offset $2q + 1$.
     - If $t = 2q + 1$ is odd, $(2c + 2q, 2q + 1)$ has odd offset $2q + 1$, whereas $(2c + 2q + 1, 2q + 2) = w_{q+1}$ ($1 \le q + 1 \le k$) is allowed.
     Thus $v_e(t)$ has the unique allowed neighbor $w_{\lceil t/2 \rceil}$ in $D_{e+1}$.

2. **Case $e = 0$:** Here $k = n$ and $v_0(t) = (t, t)$ for $0 \le t \le 2n-1$.
   - *Neighbors in $D_{-1}$:* Allowed vertices are $(2q + 1, 2q)$ ($0 \le q \le n-1$). The same parity check as in Case 1 (with $c = 0$) gives the unique allowed neighbor $(2\lfloor t/2 \rfloor + 1, 2\lfloor t/2 \rfloor)$.
   - *Neighbors in $D_{+1}$:* Allowed vertices are $(2q, 2q + 1)$ ($0 \le q \le n-1$). The grid neighbors of $(t, t)$ in $D_{+1}$ are $(t - 1, t)$ and $(t, t + 1)$. For $t = 2q$, $(2q, 2q + 1)$ is allowed while $(2q - 1, 2q)$ has odd first coordinate (or $-1$); for $t = 2q + 1$, $(2q, 2q + 1)$ is allowed while $(2q + 1, 2q + 2)$ has odd first coordinate (or $j = 2n$). Thus $v_0(t)$ has the unique allowed neighbor $(2\lfloor t/2 \rfloor, 2\lfloor t/2 \rfloor + 1)$.

3. **Case $e > 0$:** Follows immediately from Case 1 via the graph automorphism $(i, j) \mapsto (j, i)$ of $G_n$, which maps $D_d$ to $D_{-d}$ while preserving the diagonal offset $t = \min(i, j)$. $\square$

**Proposition 4 (Local Factor $k(k+1)$).** An active even diagonal $D_e$ of length $2k = 2n - |e|$ contributes exactly $k(k+1)$ valid pairs of grid edges from $D_{e-1}$ and $D_{e+1}$.

*Proof.* A valid pair of grid edges incident to $D_e$ chooses a $2$-element subset $R = \{v_e(x), v_e(y)\} \subset D_e$ with $0 \le x < y \le 2k-1$, $x = 2a$ even, and $y = 2b + 1$ odd, where $0 \le a \le b \le k - 1$. The number of such pairs $(a, b)$ is
$$\binom{k+1}{2} = \frac{k(k+1)}{2}.$$
For each valid subset $R = \{v_e(x), v_e(y)\}$, there are $2$ ways to assign which vertex of $R$ is matched into $D_{e-1}$ and which is matched into $D_{e+1}$. By Lemma 3, each assignment uniquely specifies two grid edges whose endpoints in $D_{e-1}$ and $D_{e+1}$ are allowed (and automatically disjoint since they lie on distinct diagonals). Hence there are $2 \cdot \frac{k(k+1)}{2} = k(k+1)$ valid grid-edge pairs for $D_e$. $\square$

---

## 4. Proof of the Theorem

By Lemmas 1, 2 and Proposition 4, $T(n, n(n-1))$ equals the product of $k(k+1)$ over all $n$ active even diagonals $e_{2r-1} = -(2n-2) + 4(r-1)$ ($r = 1, \dots, n$), where $k = n - |e_{2r-1}|/2$.

- **If $n$ is even:** The active indices $e_{2r-1}$ are $\pm 2, \pm 6, \dots, \pm(2n-2)$, so the half-lengths $k = n - |e_{2r-1}|/2$ consist of every odd integer $k \in \{1, 3, 5, \dots, n-1\}$, each occurring **twice** (once for $e < 0$ and once for $e > 0$). Therefore,
  $$T(n, n(n-1)) = \left(\prod_{\substack{k=1 \\ k \text{ odd}}}^{n-1} k(k+1)\right)^2 = \big((1 \cdot 2)(3 \cdot 4) \cdots ((n-1) \cdot n)\big)^2 = (n!)^2.$$

- **If $n$ is odd:** The active indices $e_{2r-1}$ are $e = 0$ (with half-length $k = n$) together with $\pm 4, \pm 8, \dots, \pm(2n-2)$ (with half-lengths $k \in \{1, 3, 5, \dots, n-2\}$, each occurring **twice**). Therefore,
  $$T(n, n(n-1)) = n(n+1) \cdot \left(\prod_{\substack{k=1 \\ k \text{ odd}}}^{n-2} k(k+1)\right)^2 = n(n+1) \cdot ((n-1)!)^2 = (n-1)!\,(n+1)!.$$

This completes the proof for all $n \ge 1$. $\square$
