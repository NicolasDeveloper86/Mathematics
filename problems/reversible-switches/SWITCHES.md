# Which switches can ever move?

[Standalone research paper](paper/switches.pdf) · [Editable LaTeX](paper/switches.tex) · [Proof and build guide](paper/README.md)

Suppose one switch is needed in the on position by the branch to its left, and in the off position by the branch to its right. Can you safely treat it as available to both? On a tree you can, under the local rule below. When the two branches meet again you may be wrong even if you can really move every switch.

## An example of fragmentation

Arrange $4k+1$ binary switches in a row. Mark $2k$ interior sites. An unmarked switch is always available. A marked switch can be toggled only when both neighbors are on. Every one of the $2^{4k+1}$ settings is a state. The marks constrain the **moves**.

* At positions $2,4,\ldots,4k$ the marks are separated. Turn all unmarked switches on, set the marked ones, then finish the unmarked ones. The graph is connected.
* Put the marks in pairs at $4j+2,4j+3$ for $0\le j<k$. A pair at 00 is permanently stuck. A pair with at least one 1 can move between 01, 11 and 10 once the unmarked neighbors are on. Thus there are $2^k$ groups indexed by the stuck pairs. A group with $r$ live pairs has $2^{2k+1}3^r$ settings.

For five switches the same 32 states form one group or two groups of 8 and 24. Here clustering **increases** fragmentation. In the original board example clustering helped connect the matchings. No universal direction of the effect should be inferred.

## General theorem

Use a finite, simple, undirected graph as the network. Every vertex has a switch with a common nonempty alphabet of symbols. The permission to update a switch depends only on its neighbors. When enabled the switch can take any symbol. An update can always be undone since the test ignores the switch itself.

For a switch $w$ and a neighbor $i$, a symbol at $w$ is **helpful to** $i$ if setting $w$ to it never turns an enabled test at $i$ into a disabled test, whatever the other symbols are. It need not enable $i$ on its own.

**Compatibility condition.** Delete $w$ temporarily. In each remaining connected component there must be a symbol at $w$ helpful to every neighbor of $w$ in that component. The symbol may differ between components. Impose this for every $w$.

On a forest each branch contains at most one such neighbor. For binary switches the requirement then just says each local test is unate, meaning increasing in some inputs and decreasing in others, with irrelevant inputs allowed. Two tests may prefer opposite settings of the very same switch.

### The test

Given a setting $x$, begin with no marked sites. In each round mark every site whose permission test could pass if already marked sites were assigned arbitrary symbols and all other sites retained their initial values. Keep old marks. Stop when nothing changes. Record the unmarked sites and their original symbols. Call this the frozen signature.

**Theorem.** Under the compatibility condition, two settings communicate if and only if their frozen signatures coincide. With $k$ marked sites, each can be set to any symbol in at most $k$ updates, possibly changing other sites. Unmarked sites never change. The test stabilizes within $n$ rounds, where $n$ is the number of sites.

**Optimal worst-case distance.** A reachable pair requires at most $4k-5$ updates for $k\ge2$, one for $k=1$ and zero for $k=0$. These bounds can all be attained when the alphabet is unrestricted. The largest possible distance for binary sites alone remains a separate question.

For finite alphabets, one can evaluate a local test by putting every marked neighbor in a symbol helpful to that test. If a successful assignment exists, successive helpful substitutions preserve success. One need never enumerate all global settings.

The test also applies to [pairings on trees of fused polygons](../constraint-geometry/FUSED.md). There a shared side lets one polygon change how expensive it is to flip the next one. The costs have a one-way dependence that also lets us count groups by size.

## Proof

**1. Closure and invariance.** Call a set stable at $x$ if no outside site can be enabled by changing only sites of the set. The procedure gives the least stable set $S$, since every round stays inside every stable set and a round with no increase proves stability. Each strict increase marks a fresh vertex. If $x$ changes in one legal step at $u$, every stable set contains $u$. Allowing arbitrary changes on any such set therefore gives exactly the same possibilities before and after the step. Reversibility gives the converse. Thus $S$ and all values outside it are invariant.

Restrict updates to $S$ with the exterior held fixed. The same iteration still marks all of $S$. In general call a working set **free** when all its sites are marked by the iteration restricted to it. Freeness is also invariant under allowed updates within that set.

**2. Fixing a helpful switch.** Suppose $S$ is free and we retain a subset $D$ of $S$ after fixing $w$ in $S$ outside $D$. Assume the only possible neighbor of $D$ in $S$ outside $D$ is $w$. If its current symbol helps all its neighbors in $D$, then $D$ is free by itself. Replay the marking rounds on $S$ keeping just sites of $D$. An enabling assignment for a site in $D$ can always be modified to use the fixed helpful symbol at $w$. The rest of the removed sites cannot be seen by that test.

**3. Reaching one target.** Pick any enabled site $w$ in the nonempty free set. Such a site exists or the first marking round would be empty. If $w$ is the target, set it as desired. Otherwise set $w$ to a helpful symbol for the component of the graph minus $w$ containing the target. This is legal. Freeness persists. Restrict to the intersection of that component with $S$, which is free by step 2. Recurse. Each stage removes at least one site and uses at most one update.

**4. Joining two settings, original bound.** Work on their common free set $S$, with the same exterior. Grow a simple path in the induced subgraph on $S$ until its final vertex $w$ has no unused neighbor in $S$. All its neighbors in $S$ lie on the earlier path and can still reach each other after deleting $w$. For an isolated vertex choose any symbol. Otherwise choose a common helpful symbol for those neighbors.

Starting from each setting separately, use step 3 to give $w$ that same value. Step 2 now applies to all of $S$ except $w$. Recurse on that smaller set and reverse the second preparation. With $k$ active sites the two preparations cost at most $2k$ updates, summing to at most $n(n+1)$. Together with step 1 this proves the criterion.

## Sharp distance

The [paper, Sections 4–6](paper/switches.pdf#page=4) improves the original quadratic argument. In a connected graph choose a root. Give every other switch a reference symbol helpful toward the root. At an enabled switch, handle the branches away from the root first. At the end of each such branch, every changed neighbor now helps the junction, so it can be used again. Its final setting serves the root side. The recursive construction costs at most $2k-1$ updates per endpoint.

For $k\ge3$ choose a marked root distinct from the first enabled site used at either end. This saves an update on each side. Leaving the root open on both routes and connecting its two values in a single update saves one more. The bound is $4k-5$. For two sites at most three moves suffice by setting one site to help the other and then finishing both. Disconnected graphs follow by adding the bounds over components.

The matching lower bound uses a star with $m=k-1$ leaves. A leaf can change only when the center selects it by its own index. The center can change only if all leaf values belong to $\{X,H\}$ or all belong to $\{Y,H\}$. Start with all $X$, finish with all $Y$ and reset the center to zero, which selects no leaf. Between two center changes only one leaf can change. At the transition between the two sets of allowed leaf vectors at least $m-1$ leaves have to pass through $H$. Hence there are at least $2m-1$ leaf changes and $2m$ center changes. The route that changes all but one leaf to $H$, the last directly to $Y$ and the others from $H$ to $Y$ attains that cost. For $k=4$ this takes exactly eleven moves.

## Where it breaks

**Every graph with a cycle admits failing binary unate rules.** Use a simple cycle consisting of a path of $r\ge 2$ bits and a detector joining the two ends. Ignore any extra wires and keep outside vertices disabled. Each path bit can flip precisely when its left neighbor is 1 and its right neighbor is 0, with fictitious values 1 and 0 at the left and right boundaries. The detector can flip precisely when the first path bit is 0 and the last is 1. Path gates ignore the detector.

Start with the path all zero. The only reachable path strings are $1^j0^{r-j}$, since a move shifts the boundary by one place. All occur, but the detector can never flip. The marking rule nevertheless marks the path from left to right and then the detector. Two starts differing only at the detector have identical frozen signatures, including all the unchanged sites outside the cycle, and cannot communicate. This shows that **forests are exactly the graph shapes where the test works for every choice of binary unate gates**. Some cyclic networks satisfy the compatibility condition and the theorem still applies to them.

**Even checking true mobility can fail on a loop.** In cyclic order $a,b,c,d$, allow a flip at each site under the following conditions.

| Site | Permission |
| --- | --- |
| $a$ | $b=d=0$ |
| $b$ | $a=0$ or $c=0$ |
| $c$ | $b=d=1$ |
| $d$ | $a=1$ or $c=1$ |

The exact components in that bit order are

~~~text
0000  0100  1000  1001  1100  1101  1110  1111
0001  0010  0011  0101  0110  0111  1010  1011
~~~

Every bit changes in both. Direct substitution checks no edge crosses the rows. The [finite checker](check_switches.js) also verifies connectivity inside each row.

**A non-unate gate can fail on a path.** In $a,b,c$, enable $a$ when $b=0$, enable $c$ when $b=1$, and enable $b$ when $a=c$. The last test has no universally helpful symbol for either input. The quantity equal to $c$ when $b=0$ and to $a$ when $b=1$ cannot change. Its two classes are connected sets of four states each, with all bits mobile.

## Evidence and scope

[SwitchLinear.lean](SwitchLinear.lean) proves the linear common-state construction. [SwitchSharp.lean](SwitchSharp.lean) proves the upper bound of $4k-5$ for $k\ge2$. [SwitchStar.lean](SwitchStar.lean) proves the matching lower bound for every $k\ge2$ with $k+3$ symbols. It uses the integer function in Section 11. The written proof in Section 6 needs only $\max(3,k)$ symbols.

[The distance checker](check_linear.py) verifies the legality of the recursive routes on 472,040 starting cases and the distance bound on 8,506,650 ordered pairs. Direct search on the stars for $k=2,\ldots,9$ returns $3,7,11,15,19,23,27,31$ updates.

[SwitchCore.lean](SwitchCore.lean) states the update rule, stability, and restriction lemma. [Pivot.lean](Pivot.lean) formalizes the simple path argument. [SwitchReach.lean](SwitchReach.lean) proves the two directions, the bound, the forest specialization and equality with the round procedure. The declarations are in namespace `SwitchNet`. The code permits a redundant update that leaves a symbol unchanged. Removing such steps leaves the same reachability relation and upper bound. The mathematical round test quantifies over assignments. The JavaScript implementation and the counterexamples are separate from the Lean proof.

The [enumerator](check_switches.js) compares actual breadth-first components, actual moving sites and the frozen signatures. It covers every binary unate gate assignment on each tree shape through five vertices, including constants and ignored inputs. Additional tests cover every compatible binary rule on a triangle, a square and a triangle with a leaf. In total it checks 746,542 gate assignments and 23,014,948 settings, and verifies three negative controls. The all-cycle construction above is a written argument.

## Prior work

The [detailed historical comparison](SWITCH_PRIOR_ART.md) identifies an exact Boolean formulation of the marking test, compares the branch condition to reversible planning and gives a minimal example distinguishing the two principal earlier cases.

[Hartarsky, *Bisection for kinetically constrained models revisited*, §2.1 and Observation 3](https://arxiv.org/pdf/2104.07883#page=3) already describes components by eventual updates and frozen values for models with a common facilitating event at each site. Setting a site to its facilitating state helps all its uses. [Cancrini, Martinelli, Roberto and Toninelli](https://arxiv.org/abs/math/0610106) develop the connection to bootstrap percolation. [Martinelli and Toninelli](https://arxiv.org/abs/1202.3907) study facilitated spin models on trees. The common-preference case has clear precedents.

Here a site may help one branch only at 0 and another only at 1. No single site-wise relabeling makes both requirements increasing. The part to compare further is the criterion allowing preferences to differ across components after deleting the source, its constructive bound and the universal forest boundary. This comparison does not establish priority.
