# Lean proofs for the five- and six-diamond

Formal proofs accompanying the article "Multicolor Ramsey numbers of the five- and six-diamond in the Boolean lattice" by Dustin Zander.

## Statements

- `LargeValues.large_values` in [`LargeValues.lean`](LargeValues.lean): there is a number K with Rₖ(D₅) = Rₖ(D₆) = 4k for all k ≥ K.
- `Gutachten.hauptsatz` in [`FixedGap/Main.lean`](FixedGap/Main.lean): one constant C satisfies 4k ≤ Rₖ(D₅) ≤ Rₖ(D₆) ≤ 4k + C for all k ≥ 1. `Gutachten.grenzwert` in the same file: Rₖ(D₅)/k and Rₖ(D₆)/k tend to 4.
- `ExactValues.exact_values` in [`ExactValues.lean`](ExactValues.lean): Rₖ(D₅) = Rₖ(D₆) = 4k for 1 ≤ k ≤ 7.

Apart from the poset `D j`, which is defined at the top of `FixedGap/Main.lean`, `large_values`, `hauptsatz` and `exact_values` use only notions from Mathlib. To see what is claimed, read this definition and the statements repeated in [`FixedGap/Check.lean`](FixedGap/Check.lean) and [`Check.lean`](Check.lean). The build fails if a theorem no longer agrees with the statement repeated there, or if a proof uses axioms other than `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

## Building

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

Lean 4.37.1 and Mathlib v4.37.1 are pinned. The first command downloads compiled Mathlib files. After that, a clean build of this package took under five minutes on a six-core desktop computer, and the replay with `leanchecker` about 15 minutes.

To replay the proofs, including the Mathlib files they use, in Lean's kernel, run this after building:

```sh
lake env leanchecker --fresh Check
```

## Structure

| Part | Content | Article |
|---|---|---|
| `FixedGap/` | proof of 4k + C, ten files | Sections 2 to 6 |
| `SevenColors/` | proof for at most seven colors, 93 files, see [MODULES.md](MODULES.md) | Section 8 |
| `LargeK/` | proof of 4k for all large k, 26 files | Section 7 |
| `LargeValues.lean` | the values for large k, stated like the other theorems | Section 9 |
| `ExactValues.lean` | the values for k ≤ 7, stated with the same poset and the same notion of a copy as the other theorems | Section 9 |
| `Check.lean` | statements and axioms | Section 9 |

In `FixedGap/`:

| File | Content | Section |
|---|---|---|
| `Basic.lean` | cubes, forks, costs, auxiliary lemmas | 2 |
| `Extremal.lean` | extremal colorings, loss of a set | 2 |
| `Average.lean` | few colors on average on one level | 3 |
| `Replace.lean` | replacing one point in many sets at once | 4 |
| `Ramsey.lean` | finite Ramsey theorem for s-sets | 5 |
| `EightPoints.lean` | homogeneous levels, contradiction on eight points | 5, 6 |
| `Descent.lean` | lower bound 4k, passing to an extremal interval, limit | 1, 2 |
| `Proof.lean` | assembly | 2 |
| `Main.lean` | statement with Mathlib notions, sanity checks | 9 |
| `Check.lean` | statements and axioms | 9 |

In `LargeK/`, each group of files corresponds to a part of Section 7:

| Files | Content | Section |
|---|---|---|
| `Setup` | states, prices, the theorem for large k as a statement | 7.1 |
| `Spacing`, `OldColors` | hits of one color in a row, charging the first two positions | 7.2 |
| `SearchTree`, `Levels`, `Ledger`, `Account`, `StepFirst` | the step at price 5/2, by a finite search tree for twelve points | 7.3 |
| `LastRow`, `Crossing`, `Path`, `Exchange`, `Cut`, `Triples`, `Balance`, `FreshCuts`, `Total`, `StepSecond` | the step at price 2 with a prescribed point; `LastRow` also contains the proof for the last row | 7.4, 7.5 |
| `Positions`, `Comparisons`, `Selection` | choosing rows with Ramsey's theorem | 7.6 |
| `NewColors`, `Steps`, `Reserve`, `Phases`, `Assembly` | the two phases and the end of the proof | 7.7 |

In `SevenColors/`, comments write `A(p,b)` for the statement A(p,b) of Section 8.1: there is no coloring of the nonempty subsets of a set with 4p + 3 − 2b points with p colors that has no monochromatic induced D₆ and in which b given colors contain no fork. Lean calls it `Anker p b (4*p+3-2*b)`. The files marked as generated contain search trees and tables that were written by programs. Lean checks them in its kernel, so these programs are not needed to trust the result. They are in [`../search`](../search/README.md).

Many names are German. `Raute` is a diamond, `Anker` an anchor, `Farbe` or `farben` a color or colors, `gesperrt` means blocked, `Regeln` are the local rules, `Baum` is a tree, `sechsVerlust` bounds the loss, `treffer` counts sets of a given color, `Schluss` is a conclusion, `Hauptsatz` (main theorem) the bound 4k + C, which was the main theorem of version 1.0.0, and `Gutachten` means review. In `LargeK/`, `Gross` means large, `Halb` refers to the step at price 5/2, `Stand` is a state, `preis` a price, `Zahlung` a payment, `Schritt` a step, `Reihe` a row, `Weg` a path, `Abschluss` the last row and `Auslese` the selection.

Lean proves that the numbers K and C exist. The numerical values in Sections 4 and 5 of the article are not part of the formal proof, and Lean uses other constants there. The constants in Section 7 are nearly the same in Lean.

## Use of AI

Agents based on OpenAI Codex and Anthropic's Claude contributed extensively to finding the proofs and to this formalization. The author directed the project and takes responsibility for the content.

## License

Copyright 2026 Dustin Zander. Released under the [Apache License 2.0](LICENSE).
