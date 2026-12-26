# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
"""Compare newly generated Lean files with the published ones.

Usage: compare.py NAME DIRECTORY_WITH_NEW_FILES DIRECTORY_WITH_PUBLISHED_FILES
Comments, white space and the prefix `SevenColors.` in module names are ignored.
Everything else has to agree exactly. The exit code is 1 if a file differs.
"""
import re
import sys
from pathlib import Path

EXPECTED = {'nine': r'Mehr9(Kopf|GKopf|GTafel|Alle|Ende|Baum[A-R])', 'ten': r'Zehn(Kopf|Baum[A-C]?)',
            'eleven': r'Dritt(Tafel|Codes|Baum[A-E]?)'}


def core(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith('-/', i):
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return re.sub(r'--[^\n]*', '', ''.join(out)).replace('SevenColors.', '').split()


name, new, old = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
wanted = {p.name for p in old.glob('*.lean') if re.fullmatch(EXPECTED[name], p.stem)}
found = {p.name for p in new.glob('*.lean')}
bad = sorted(wanted ^ found) + [f for f in sorted(wanted & found)
                                if core((new / f).read_text()) != core((old / f).read_text())]
print(f'{name}: {len(wanted)} files,', 'all agree' if wanted and not bad else 'DIFFERENT: ' + ' '.join(bad))
sys.exit(not wanted or bool(bad))
