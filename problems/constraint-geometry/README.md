# Rows and polygons

[Mathematics](../../README.md) · [Coloring puzzle](colors.html) · [Ordered products](PRODUCT.md) · [Hexagons](HEXAGONS.md) · [Fused polygons](FUSED.md)

[Play the eight-cell puzzle](colors.html) by opening the file in a browser. Both layouts have ten legal rows. In the first layout you can reach only five of them from any start. Move one equality sign one space to the right and you can reach all ten. Each interior cell can change in either layout. The barrier only becomes visible when you look at the whole row.

This investigation began with [prescribed marks on one diagonal of a grid](../a403080/COMPONENT_COUNT.md). On a six-by-six board one pattern allows 64 mutually reachable pairings. Another also allows 64, split into groups of 28 and 36. A group, or connected component, includes exactly the solutions you can get to from a starting solution by a sequence of allowed moves.

## Results

| System | What changes | What stays the same | What happens to the groups |
| --- | --- | --- | --- |
| [Eight cells and three colors](COLORS.md) | Move an equality one space | Ten colorings and all interior cells mobile | Two groups of five join. The number of groups joined by one shift is unbounded on longer rows. |
| [Chain of hexagons](HEXAGONS.md) | Move one pendant edge from one end to the other | $2^n$ pairings for $n$ hexagons | With at most three pairs replaced per move, a single group breaks into $2^n$ isolated solutions. |
| [Two pentagons and a hexagon](FUSED.md) | Move one branch | Eight pairings in four groups | Group sizes change from 4, 2, 1, 1 to 2, 2, 2, 2. |
| [Cards showing permutations](PRODUCT.md) | Move a copy instruction | Two solutions and the same largest interval capacity | The two solutions can be joined in only one of the layouts. This is a counterexample to a proposed simplification without its stability hypothesis. |

In every comparison the move budget stays fixed. Clustering constraints can either help or hinder movement.

### How the proofs fit together

* **Rows.** A legal row records a sequence of steps. Its count ignores the physical widths of the repeated blocks. Its moves depend on those widths. For cyclic colors we get a complete test, including the exact size of each group. For more general group-valued steps we prove when a single roomy interval can implement changes anywhere between fixed blocks, and compute a universal threshold by a finite procedure.
* **Pairings.** For separate cycles joined by bridges each bit costs a fixed amount to change. With polygons glued along sides to form a tree, neighboring bits can affect the costs. We prove that this influence goes in one direction across each side. For any allowed move there is a sequence changing one face at a time under the same budget. The [counting algorithm](fused.py) computes the entire distribution of group sizes from the patch.

**Connection to switches.** The [general switch theorem](../reversible-switches/README.md) concerns restrictions on which sites can change. It applies to the polygon gates after the written reduction. For a coloring puzzle, the rules also restrict which rows are legal. Knowing which cells can change does not always determine the group.

## Proof and verification record

The proofs of the coloring, ordered-product and polygon results appear in the individual notes. The polygon reduction and counting formulas are outside the scope of the switch formalization. The checks below compare predictions against small cases.

Run these commands from this folder with Python 3.10 or newer and assertions enabled. They use only the standard library.

~~~sh
python -B check_colors.py
python -B check_products.py
python -B check_threshold.py
python -B check_hexagons.py
python -B check_fused.py
python -B check_budgets.py
~~~

| Check | Scope of the passing run |
| --- | --- |
| [Colors](check_colors.py) | 32,274 cyclic cases, 4,173 additional abelian cases and the longer examples |
| [Ordered products](check_products.py) and [threshold](check_threshold.py) | 2,816 nonempty interval cases, the failing example and 960 product and length cases |
| [Cycles and bridges](check_hexagons.py) | 3,890 instances |
| [Fused polygons](check_fused.py) | 2,125 labeled patches with 28,586 matchings, comparing every group and the independent distribution calculation |
| [All move budgets](check_budgets.py) | 552 labeled inputs, 5,528 budgets and 38,208 multi-face differences tested across all intermediate orders |

## Historical status and next question

The [row review](ROW_PRIOR_ART.md) derives the abstract word threshold from a directed-path theorem and a finite-group observation. The [polygon review](POLYGON_PRIOR_ART.md) traces the local cost calculation to earlier work on dimers. The single-space displacement, permanent direction of influence and freedom to choose any order of face changes remain candidates for further historical checking.

Research notes dated 15 December 2026. The starting problem is Dawid Ryłko's [OEIS A403080](https://oeis.org/A403080). Aarush Vankadari and Neon gave the maximum-score proof. James Propp suggested looking for switches in the earlier one-line counting problem. See the [grid project's sources](../a403080/SOURCES.md). The other systems here are separate investigations.

The two reviews record the searches, comparisons and limitations. Books, unpublished work, repositories and paywalled literature have incomplete coverage. Historical priority for the exact refinements is unsettled.

**Next question.** Do the single-face replacements remain sufficient when three faces meet at one vertex? A shared vertex can invalidate the detour bound and the one-way cost calculation. For a fixed planar drawing, compare all short alternating moves against reversals of bounded faces alone. Start with a tetrahedron, then a wheel with the center split to keep degree at most three. Test equality of the full partitions at every even budget. Retain the smallest discrepant example if one occurs.
