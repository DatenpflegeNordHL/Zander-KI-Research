# Search programs

The proof of the local exclusion on 24 points, which Theorem 1.3 uses for seven colors, contains three finite searches, on nine, ten and eleven points. The programs in `programs/`, developed by Dustin Zander with the help of AI agents, found the search trees and wrote them as Lean files. They are included so that others can see how the trees were made and can run the searches again.

The tables and search trees for eight, nine and ten colors and for the explicit bound were written by other programs, which are not included.

**The proofs do not depend on these programs.** Lean checks every tree in its kernel, whatever wrote it.

| Search | Programs | Lean files in `../lean/SevenColors` |
|---|---|---|
| nine points | `mehr9_*` | `Mehr9Kopf`, `Mehr9GKopf`, `Mehr9GTafel`, `Mehr9BaumA` to `Mehr9BaumR`, `Mehr9Alle`, `Mehr9Ende` |
| ten points | `zehn_erzeugen.py` | `ZehnKopf`, `ZehnBaumA` to `ZehnBaumC`, `ZehnBaum` |
| eleven points | `dritt_*` | `DrittTafel`, `DrittCodes`, `DrittBaumA` to `DrittBaumE`, `DrittBaum` |

## Running

```sh
bash run.sh              # all three searches, side by side
bash run.sh ten          # only one of them
```

The script runs the searches in a temporary directory and compares the result with the published Lean files. Only comments, white space and module prefixes may differ. It does not change the Lean files.

You need bash, g++ with C++20 and Python 3. The search on nine points also needs the Python packages numpy and highspy. On a six-core desktop computer the three searches together took under four minutes, with g++ 13.3, Python 3.12, numpy 2.5.5 and highspy 1.16.1, and all 36 files agreed. Another version of highspy may find other weights. The comparison then reports a difference in `Mehr9Ende`, although the new file may be just as valid.

## How the searches work

- **Nine points.** A C++ program branches over the colors of pairs and keeps one representative of each class of partial colorings under renaming of points. In the last step the graph of one color is fixed, and linear programs solved with HiGHS give weights that exclude it. The weights are rounded to integers, and Lean checks the resulting inequalities.
- **Ten points.** The case that one of the three anchor colors has no pair at all. The program searches over the colors of the pairs, one point at a time. A branch ends when all three colors are blocked, when a count gives a contradiction, or when it reduces to an earlier pattern.
- **Eleven points.** The case of nine points without a pair of one color, together with two further points that are joined by a pair of this color. The C++ program works in the same style and refers back to patterns that are already refuted.

Names and comments in the programs are German, as in the Lean files. `erzeugen` means generate, `Baum` tree, `Tafel` table, and `Kopf` head.
