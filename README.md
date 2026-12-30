# Five- and six-diamonds in the Boolean lattice

This repository contains an article by Dustin Zander and formal proofs in Lean 4 of its four theorems.

D<sub>j</sub> is the poset with a minimum, a maximum and j pairwise incomparable elements between them. R<sub>k</sub>(D<sub>j</sub>) is the least n such that every coloring of the subsets of an n-element set with k colors contains a monochromatic induced copy of D<sub>j</sub>.

1. There is a number K with R<sub>k</sub>(D₅) = R<sub>k</sub>(D₆) = 4k for every k ≥ K.
2. There is a constant C with 4k ≤ R<sub>k</sub>(D₅) ≤ R<sub>k</sub>(D₆) ≤ 4k + C for every k ≥ 1.
3. R<sub>k</sub>(D₅) = R<sub>k</sub>(D₆) = 4k for 1 ≤ k ≤ 10.
4. R<sub>k</sub>(D₅) ≤ R<sub>k</sub>(D₆) ≤ 4k + 999,430 for every k ≥ 1.

The number K is enormous, and we do not compute it. The fourth theorem gives an explicit value for C. This work does not settle the range 11 ≤ k < K.

## What is proved where

| Statement | Article | Lean |
|---|---|---|
| Theorem 1.1, large k | complete proof | `LargeValues.large_values` in `lean/LargeValues.lean` |
| Theorem 1.2, all k | complete proof | `Gutachten.hauptsatz` in `lean/FixedGap/Main.lean` |
| Limit R<sub>k</sub>/k → 4 | corollary | `Gutachten.grenzwert` in `lean/FixedGap/Main.lean` |
| Theorem 1.3, k ≤ 10 | complete proof of the lower bound, three lemmas for the upper bound for k ≤ 7, outline of the finite parts and of the steps for k = 8, 9, 10 | `ExactValues.exact_values` in `lean/ExactValues.lean` |
| Theorem 1.4, explicit bound | one lemma, outline of the rest | `ExplicitBound.explicit_bound` in `lean/ExplicitBound.lean` |

For the finite parts of Theorem 1.3, for its cases k = 8, 9, 10 and for Theorem 1.4 the Lean source is the proof. For K in Theorem 1.1 and C in Theorem 1.2, Lean shows only that such numbers exist.

For D₅ and k ≤ 7 the values were announced earlier in [leyu2008/five-diamond-ramsey](https://github.com/leyu2008/five-diamond-ramsey). For two colors, R₂(D₅) = R₂(D₆) = 8 was announced earlier in [octopus-sios/math-killer](https://github.com/octopus-sios/math-killer). Versions 1.0.0 and 1.1.0 of the article did not mention this for D₆. We have not checked these projects.

## Contents

- `article/`: the article as LaTeX source and PDF.
- `lean/`: the Lean package. Its [README](lean/README.md) explains how to check it.
- `examples/check_examples.py`: recomputes the worked examples of the article in a few seconds with plain Python.
- `search/`: the programs that wrote the generated Lean files for at most seven colors, with a script that runs them again and compares the result. See its [README](search/README.md).

## Methods and tools

- **Checking.** All four theorems were proved in Lean 4 with Mathlib, and Lean's kernel checks these proofs. `leanchecker` replayed them independently of the build.
- **Searching.** Our own programs in C++ and Python searched the case distinctions on nine, ten and eleven points and wrote them as Lean files. Linear programs solved with HiGHS gave the weights for part of the nine-point case. Further programs of this kind produced the tables and search trees for eight to ten colors and for the explicit bound.
- **AI agents.** Some agents looked for proofs and others, without knowledge of that work, tried to find errors in them.

Dustin Zander developed a research system for this project, with AI agents writing much of its code. It consists of the following parts:

- a register of all statements with their status and evidence, and a list of failed approaches,
- a check that compares every new task with everything already done, to avoid repeated work,
- a runner that gives tasks to several agents, each in its own copy of the project,
- acceptance rules: a result is marked as checked only after it has been confirmed by Lean, by a second program or by a reader, usually another AI agent, who does not know how it was found,
- the search programs, which wrote the generated Lean files.

The search programs for at most seven colors are part of this repository, in `search/`. Those for the later cases and the other parts of the system are only described here. Lean checks all generated files itself.

The correctness of the four theorems rests only on Lean and on the statements being the intended ones. The other tools helped to find the proofs.

## Versions

- 1.2.0 extends Theorem 1.3 from seven to ten colors (Section 8.4 of the article, `lean/TenColors/`) and adds Theorem 1.4 (Section 9, `lean/ExplicitBound/`). The section on formal verification is now Section 10.
- 1.1.0 adds Theorem 1.1 with its proof (Section 7 of the article, `lean/LargeK/` and `lean/LargeValues.lean`) and a description of the research system. Theorem 1.2 and the case k ≤ 7 of Theorem 1.3 were already in version 1.0.0, where they were numbered 1.1 and 1.2.
- 1.0.0 is the first version, [doi:10.5281/zenodo.25657586](https://doi.org/10.5281/zenodo.25657586).

## Citation

Dustin Zander, *Multicolor Ramsey numbers of the five- and six-diamond in the Boolean lattice*, 2026, [doi:10.5281/zenodo.25657585](https://doi.org/10.5281/zenodo.25657585). This DOI always leads to the latest version.

## Use of AI

Agents based on OpenAI Codex and Anthropic's Claude contributed extensively to finding the proofs, to the formalization and to the text. The author directed the project and takes responsibility for the content.

## License

Copyright 2026 Dustin Zander.

- The article in `article/` is available under [CC BY 4.0](article/LICENSE).
- Everything else, that is the Lean code and all programs in `search/` and `examples/`, is released under the [Apache License 2.0](LICENSE).
