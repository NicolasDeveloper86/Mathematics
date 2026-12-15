# How much of the switch theorem was already known?

Review date 15 December 2026. Read alongside [the theorem and proof](SWITCHES.md) and [the comparisons for the other systems](../constraint-geometry/README.md#historical-status-and-next-question).

**Verdict.** The marking algorithm has a known Boolean formulation. The characterization of groups by frozen values is also known for an important family of constrained spin models. The strongest remaining question is whether a previous result already proves the test exact **when the same switch helps different branches at opposite values, with feedback allowed**. I found no such statement or direct deduction in the sources checked. This is a candidate extension, with priority unresolved.

## An example that distinguishes the claims

Arrange three switches $A,B,C$ in a line. A digit 1 means on.

* $A$ can flip when $B=0$.
* $C$ can flip when $B=1$.
* $B$ can flip when $A=C=1$.

The complete list of groups is below. Consecutive settings in each row differ by one legal flip.

| Settings in order $ABC$ | What can ever change? | Principal trapspace, with a dash for a free coordinate |
| --- | --- | --- |
| 000 ↔ 100 | A | -00 |
| 010 ↔ 011 | C | 01- |
| 001 ↔ 101 ↔ 111 ↔ 110 | A, B and C | --- |

All three switches can change in the last group, yet only four of the eight settings occur there. The marking test works by comparing the **two** records. Marking every switch from a start does not by itself guarantee that every target is reachable.

**Why the distinction is real.** Even the partition into groups cannot be realized by any binary system on these same switches having one universally helpful value per switch. If 1 were helpful at $B$, then the move $000\to100$ would also allow $010\to110$. If 0 were helpful, $010\to011$ would also allow $000\to001$. Both conclusions join different groups. In each two-state group a direct flip is unavoidable. This argument covers arbitrary wiring and arbitrary renaming of the two values.

The obstruction even survives adding auxiliary switches that start and end at a single common reset setting for every encoded state, with the three visible coordinates unchanged. Along the old path fix $B$ at its globally helpful value and skip updates to $B$. All other updates remain legal by helpfulness. This produces the forbidden projected path with the auxiliaries reset. This rules out that specific simulation, leaving other encodings open.

A directed acyclic system with free choice whenever a gate passes cannot produce this partition either. Each component of such a system is a whole subcube. To see this, take the switches in dependency order. A new binary switch gives two copies of each previous group. They are joined if its gate can ever pass, otherwise they remain separate. The last row above varies in three coordinates yet has size four. Our undirected path has directed feedback in **both** adjacent pairs.

**Exhaustive comparison.** [The new check](check_prior_art.py) runs through all $16^3=4096$ tables on three labeled binary sites. Each of the three gates may be any function of the other two. Actual groups come from single-switch search. The comparisons are between entire partitions of the same eight states. The classes overlap.

| Rule family | Tables | Distinct partitions |
| --- | ---: | ---: |
| All gates | 4,096 | 958 |
| A globally helpful value at each site, arbitrary wiring | 1,180 | 258 |
| Directed acyclic dependencies, arbitrary tests | 488 | 122 |
| Unate gates supported on the fixed path A–B–C | 224 | 124 |

Exactly **eight** of the 124 path partitions are missing from the union of the two comparison classes. All eight arise by independently swapping the names 0 and 1 at the three sites of the displayed example. Thus there is one obstruction up to these relabelings in this comparison. With at most two binary sites every input has only one possible recipient and every unary test has a helpful value. Three sites are minimal. The enumeration checks scope, not priority.

## Constrained spin systems

**Exact special case.** [Ivailo Hartarsky, *Bisection for kinetically constrained models revisited* (2021), §2.1](https://arxiv.org/pdf/2104.07883#page=3) gives each site $w$ a distinguished subset $I_w$ of its states. Its neighbors test membership in the same subset. A gate is a disjunction of conjunctions of these positive membership tests. [Observation 3](https://arxiv.org/pdf/2104.07883#page=4) explicitly identifies a component by the sites that can eventually update and the states of the remaining sites. The [author's thesis, Observation 2.2.1](https://www.normalesup.org/~hartarsky/files/research/old/thesis.pdf#page=103) repeats this result.

For binary gates with one globally helpful value per site the match is exact on a finite network. Label that value infected. Each gate is increasing in its inputs in that labeling and can be written as a disjunction over its minimal sufficient sets. Number the graph vertices along a line, use site-dependent rules and choose a range covering the finite network. Only reachability is at issue here. No claim about uniform bounds on relaxation times follows from this encoding.

**Closely related algorithm and earlier bound.** [Hartarsky and Cristina Toninelli, *Kinetically constrained models*, Lemmas 3.5–3.6 and Corollary 3.7](https://arxiv.org/pdf/2412.13634#page=26) explicitly give the legal-path criterion via equality of bootstrap closures for their binary update-family model. The proof of Lemma 3.6 constructs a path of length at most $n$ to the common closure from each endpoint in finite volume. Hence $2n$ suffices for a pair in that setting. The [generalized model before Theorem 4.8](https://arxiv.org/pdf/2412.13634#page=49) still uses one facilitating event per input site.

Ordinary bootstrap closure counts initially infected sites, even if permanently stuck. Our marks count sites that may update. For example an isolated, always-disabled infected site belongs to the bootstrap infected set and stays unmarked. In the common binary case the two equality tests nonetheless agree. From either start, change each successively enabled site to the helpful value, leaving helpful sites as they are. This reaches the bootstrap configuration, and each gate that can pass in the marking procedure passes at that configuration. Its enabled sites and remaining values therefore recover the switch record. Conversely the record reconstructs that configuration by filling the marked sites with helpful values. The earlier $2n$ bound in its domain is stronger when $k$ is large and close to $n$. The [general bound](paper/switches.pdf#page=5) is $4k-5$ for $k\ge2$ marked sites and is sharp over unrestricted alphabets.

The bootstrap link also appears in [Cancrini, Martinelli, Roberto and Toninelli, §2](https://arxiv.org/pdf/math/0610106#page=6). [Martinelli and Toninelli, §§2–3](https://arxiv.org/pdf/1202.3907#page=4) treat threshold rules on trees with a consistent facilitating state. [Couzinié, *The multicolour East model*, introduction](https://arxiv.org/pdf/2207.09782#page=2) allows several kinds of facilitation, but facilitation is tied to a transition between a particular vacancy type and the neutral state. Our enabled site can take any symbol.

## Boolean networks

**Exact algorithm, different question.** For a binary permission $g_i$ write the Boolean update as $f_i(x)=x_i\mathbin{\mathrm{XOR}}g_i(x)$. A one-coordinate asynchronous step is then exactly a legal switch flip, apart from harmless self-loops. A subcube is obtained by fixing some coordinates and letting the rest vary independently. Call the smallest subcube containing $x$ and closed under $f$ its principal trapspace $T(x)$.

[Maximilien Gadouleau, *Trapping and commutative Boolean networks*, p. 6 immediately before Example 2.4](https://arxiv.org/pdf/2604.02303#page=6) gives the recurrence from $\{x\}$ that takes the coordinate hull of the current box and its image, with convergence in at most $n$ rounds. Each round frees exactly the previously fixed coordinates whose gates pass somewhere in the current box. This is precisely the binary marking procedure, **on every graph**. The [journal version](https://combinatorialpress.com/jcmcc-articles/volume-131/trapping-and-commutative-boolean-networks/) appeared in volume 131 (2026), pp. 373–408. The new checker compares the two procedures on all 32,768 three-bit inputs, including rules outside our theorem.

[Section 3.1](https://arxiv.org/pdf/2604.02303#page=7) defines the trapping graph by edges $x\to y$ when $y\in T(x)$. Then $T(y)\subseteq T(x)$. Equality of the two frozen records is therefore mutual reachability in the trapping graph. Our binary conclusion can be restated as follows.

> For branch-compatible controlled flips, the strongly connected components of the trapping graph are exactly the connected components under actual single-coordinate updates.

Equality of the two **partitions** leaves room for one-way edges between groups in the trapping graph. In the example above, $000\in T(111)$ but no real path takes 111 to 000. Also the flips do not commute. From 101, flipping A first disables B while flipping B first disables A. The classification of commutative networks in §5 does not apply.

[Naldi, Richard and Tonello, *Linear cuts in Boolean networks*, Definition 1 and Proposition 2](https://arxiv.org/pdf/2203.01620#page=4) give an earlier formulation using permissive trajectories and the smallest trap space containing a point. Their [Definition 3](https://arxiv.org/pdf/2203.01620#page=5) requires linear vertices meeting every directed cycle. Under our encoding each $f_i$ depends on its own input. A vertex with a genuine external input has a self-loop yet is not linear, so the direct encoding fails the cut condition. [Richard and Tonello, *Attractor separation and signed cycles*, §2](https://arxiv.org/pdf/2206.11651#page=5) study separation by disjoint hulls or trap spaces. In our example the full cube contains both smaller boxes, so disjointness is too strong. Unateness here applies to $g_i$. Under the XOR translation $f_i$ itself need not be unate.

## Automated planning

**Exact relaxation.** Represent each finite-valued switch by a variable. For each enabling assignment of its neighbors give it single-variable actions between all symbols, with the same conditions in both directions. Under the all-red semantics in [Katz, Hoffmann and Domshlak, *Red-Black Relaxed Plan Heuristics*, p. 1](https://cdn.aaai.org/ojs/8644/8644-13-12172-1-2-20201228.pdf#page=1), possible values accumulate. Each variable retains its original value and acquires all symbols as soon as one enabling assignment is available. This is exactly our marking procedure on the explicit action representation. In this language the result gives **exactness of mutual delete-relaxed reachability** under the compatibility condition. The action list may be exponential in gate arity. The mathematical route bound counts actual single-site updates.

**Precedent for different branch preferences.** [Giménez and Jonsson, *The Complexity of Planning Problems With Simple Causal Graphs*, Definitions 3.1–3.4 and Lemmas 3.5–3.6](https://arxiv.org/pdf/1111.0056#page=5) discuss splitting variables with separate uses of 0 and 1, following Jonsson and Bäckström. Their 3S class requires an acyclic directed causal graph. The splitting test removes specific outgoing arcs while retaining incoming ones. Here deletion of the switch separates the branches even when each branch can influence it back. The three-switch example fails the acyclic requirement.

[The 2007 planning algorithm, Lemma 1 and proof of Theorem 2](https://cdn.aaai.org/ICAPS/2007/ICAPS07-020.pdf#page=5) already implies the directed acyclic binary case by pairing opposite actions with identical guards. This is important for the [polygon application](../constraint-geometry/POLYGON_PRIOR_ART.md#what-follows-once-the-geometry-is-reduced). Our result permits reciprocal dependence even along one edge. Conversely an acyclic system can have gates outside our helpful-symbol hypothesis.

## Earlier mechanisms and the boundary

[Macauley, McCammond and Mortveit, *Dynamics groups of asynchronous cellular automata*, Rules 156 and 201](https://web.math.ucsb.edu/~mccammon/papers/dynamics.pdf#page=16) analyze the moving boundary between runs and the invariant positions of nonsingleton runs in cyclic strings. Complementing bits in Rule 201 gives the two-on-neighbors rule in the switch example. Unrestricted switches can be held on while the constrained runs are adjusted independently. The formula for separated versus paired restrictions is an elementary application of the older obstruction. See also [Causer et al., p. 10](https://arxiv.org/pdf/2006.08673#page=10) on fragmentation in the two-spin facilitated chain.

Rule 156 supplies the boundary motion used on the path in our [cycle counterexample](SWITCHES.md#where-it-breaks). The additional switch tests for an impossible combination at the two ends, despite each end being individually mobile. Together with the positive result this gives a universal statement. Forests are exactly the undirected graphs on which **every** assignment of binary unate gates makes the test exact, allowing unused wires. Some assignments on cyclic graphs still pass. The positive theorem is in Lean. The converse and small counterexamples are written arguments with finite checks.

## Search scope and open comparisons

Searches covered indexed papers, arXiv and its full-text literature index, the Hartarsky thesis and Hartarsky–Toninelli book manuscript, cited and later work in the same research lines, and a sample of public GitHub code, repository and pull-request results. Queries combined *kinetically constrained*, *inhomogeneous*, *irreducible components*, *frozen spins*, *facilitating events*, *bootstrap closure*, *non-monotone*, *multicolour East*, *dynamics groups*, *asynchronous reversible*, *principal trapspaces*, *linear cuts*, *attractor separation*, *symmetrically reversible*, *splitting*, *cyclic causal graphs* and *mutual relaxed reachability*. GitHub queries included *kinetically constrained* with *bootstrap* or *Lean*, *bootstrap percolation* with *Lean*, *trap spaces* with *asynchronous*, and *reversible planning* with *polytree*. No corresponding formal proof was identified in that sample.

I did not verify the complete original Jonsson–Bäckström splitting-variable paper. I used the later detailed restatement. Books, subscription literature, non-English work, unpublished manuscripts, code and citations have incomplete coverage. The comparison excludes simple identifications with the models tested. It cannot exclude a more elaborate reduction or the same theorem in another language.

A follow-up for the [standalone paper](paper/switches.pdf) combined *kinetically constrained*, *irreducible components* and *diameter*, searched for *4n-5* in reconfiguration, and looked for shortest paths in symmetrically reversible planning and reachability via principal trapspaces. I did not find the full distance result in the sources examined. Equivalent bounds may use different size parameters or measures of a move.

**What is worth checking with specialists?** The permission to use different helpful symbols in different components after deleting a vertex, the proof of exactness with feedback, the sharp $4k-5$ bound when the alphabet may grow and the universal forest converse. A particularly precise search question is whether the trapping-graph and actual asynchronous components are already known to agree for these controlled flips. The Lean proof certifies the mathematical statement within its definitions. It has no bearing on who first discovered it.
