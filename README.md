# Five- and six-diamonds in the Boolean lattice

This repository contains an article by Dustin Zander and formal proofs in Lean 4 of its two theorems.

D<sub>j</sub> is the poset with a minimum, a maximum and j pairwise incomparable elements between them. R<sub>k</sub>(D<sub>j</sub>) is the least n such that every coloring of the subsets of an n-element set with k colors contains a monochromatic induced copy of D<sub>j</sub>.

1. There is a constant C with 4k ≤ R<sub>k</sub>(D₅) ≤ R<sub>k</sub>(D₆) ≤ 4k + C for every k ≥ 1.
2. R<sub>k</sub>(D₅) = R<sub>k</sub>(D₆) = 4k for 1 ≤ k ≤ 7.

Whether the value is 4k for every k is open.

## What is proved where

| Statement | Article | Lean |
|---|---|---|
| Theorem 1 | complete proof | `Gutachten.hauptsatz` in `lean/FixedGap/Main.lean` |
| Limit R<sub>k</sub>/k → 4 | corollary | `Gutachten.grenzwert` in `lean/FixedGap/Main.lean` |
| Theorem 2 | complete proof of the lower bound, three lemmas for the upper bound, outline of the finite parts | `ExactValues.exact_values` in `lean/ExactValues.lean` |

For the finite parts of Theorem 2 the Lean source is the proof. Lean shows only that the constant C exists. We do not have a useful value for it.

For D₅ and k ≤ 7 the values were announced earlier in [leyu2008/five-diamond-ramsey](https://github.com/leyu2008/five-diamond-ramsey). We have not checked that project.

## Contents

- `article/`: the article as LaTeX source and PDF.
- `lean/`: the Lean package. Its [README](lean/README.md) explains how to check it.
- `examples/check_examples.py`: recomputes the worked examples of the article in a few seconds with plain Python.
- `search/`: the programs that wrote the generated Lean files, with a script that runs them again and compares the result. See its [README](search/README.md).

## Methods and tools

- **Checking.** All proofs were written in Lean 4 with Mathlib and are checked by Lean's kernel. `leanchecker` replayed them independently of the build.
- **Searching.** Our own programs in C++ and Python searched the case distinctions on nine, ten and eleven points and wrote them as Lean files. Linear programs solved with HiGHS gave the weights for part of the nine-point case.
- **AI agents.** Some agents looked for proofs and others, without knowledge of that work, tried to find errors in them.

The correctness of the two theorems rests only on Lean and on the statements being the intended ones. The other tools helped to find the proofs.

## Citation

Dustin Zander, *Multicolor Ramsey numbers of the five- and six-diamond in the Boolean lattice*, 2026, [doi:10.5281/zenodo.25657586](https://doi.org/10.5281/zenodo.25657586).

## Use of AI

Agents based on OpenAI Codex and Anthropic's Claude contributed extensively to finding the proofs, to the formalization and to the text. The author directed the project and takes responsibility for the content.

## License

The article in `article/` is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code and all programs in `search/` and `examples/` are released under the [Apache License 2.0](lean/LICENSE).
