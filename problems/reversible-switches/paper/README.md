# Reachability and sharp distance bounds for reversible switch networks

[Read the 12-page paper](switches.pdf) · [Edit the LaTeX](switches.tex) · [Figure source](figures.py)

**[Nicolas Mendez](https://github.com/NicolasDeveloper86)** · Research draft · 15 December 2026

Nicolas Mendez initiated the project and asked whether the patterns seen in grid matchings extend to other systems. OpenAI Codex formulated the branch condition, found the sharp bound and the stars that attain it, and developed the proofs. Codex also wrote the Lean files and computational checks, ran the checks, compared prior results and drafted the paper.

The paper is self-contained. Sections 8 and 9 compare earlier results with the proposed contributions. Section 12 records the roles of the author and Codex, the open questions and the limits of the literature search. The draft awaits independent review. Priority remains unresolved.

For a first reading, Figure 1 shows why individual mobility does not imply joint freedom. Figure 3 gives four switches that require eleven updates. Theorem 1 proves the exact worst-case bound $4k-5$ for $k\ge2$ marked sites under branch compatibility, allowing the number of symbols to grow with $k$.

## Verify the results

From the directory **containing** this paper folder, use Python 3.10 or later, Node.js and Lean 4.36.0 as pinned in [lean-toolchain](../lean-toolchain). The proofs use only Lean core. No additional packages are needed for the checks. Leave Python assertions enabled.

```sh
python -B check_lean.py
node check_switches.js
python -B check_prior_art.py
python -B check_linear.py
```

If Lean is outside the executable search path, use `python -B check_lean.py --lean /path/to/lean`. The [audit script](../check_lean.py) compiles the six modules in order with a fresh temporary build directory. It requires all 21 named reports and rejects warnings and dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

| Part of the paper | Lean statement or other evidence |
|---|---|
| Model, graph arguments and restriction | [SwitchCore](../SwitchCore.lean) and [Pivot](../Pivot.lean) |
| Reachability, finite rounds and the positive forest case | [SwitchReach](../SwitchReach.lean) proves `reach_iff`, `test_correct` and `forest_reach_iff` |
| Common reference configuration | [SwitchLinear](../SwitchLinear.lean) proves `canonical_linear` and `linear_route` |
| Sharp upper bound | [SwitchSharp](../SwitchSharp.lean) proves `sharp_route` |
| Sharpness for every $k\ge2$ | [SwitchStar](../SwitchStar.lean) proves `Star.tight` via the integer function in Section 11 using $k+3$ symbols |
| Stars with $\max(3,k)$ symbols and the obstruction on every cycle | Written proofs in Sections 6 and 7 |

The [switch enumerator](../check_switches.js) checks small graphs by constructing the legal moves. The [three-bit comparison](../check_prior_art.py) compares whole partitions for all 4,096 rule tables. The [distance checker](../check_linear.py) checks constructed routes and shortest distances, including the smaller-alphabet stars for $2\le k\le9$. Section 10 lists the case counts. These finite checks supplement the proofs.

## Rebuild the paper

From **inside** this folder, run the following command with Tectonic (tested with 0.17.0). The first build may download standard TeX resources.

```sh
tectonic --untrusted switches.tex
```

The four vector figures are supplied in the `figures` directory. To redraw them, run `python -B figures.py` before typesetting. Only this optional step needs ReportLab (tested with 4.4.9 and its bundled Vera fonts).
