#!/bin/bash
# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
# Runs the searches again and compares the result with the Lean files in ../lean/SevenColors.
# Usage: bash run.sh [nine] [ten] [eleven]      (default: all three, side by side)
# Needs bash, g++ with C++20, Python 3, and for "nine" the Python packages numpy and highspy.
# Set PY to use another Python for "nine", for example PY=~/venv/bin/python.
# Everything is written to a temporary directory. The Lean files are not changed.
set -eu
here=$(cd "$(dirname "$0")" && pwd); export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
one() {
    local d="$tmp/$1"; cp -r "$here/programs" "$d"; cd "$d"; mkdir out
    case $1 in
        nine)   bash mehr9_erzeugen.sh; mv Mehr9*.lean out/ ;;
        ten)    python3 zehn_erzeugen.py out ;;
        eleven) bash dritt_erzeugen.sh out ;;
        *)      echo "unknown search: $1"; return 1 ;;
    esac > log 2>&1 || { echo "$1: search failed"; tail -5 log; return 1; }
    python3 "$here/compare.py" "$1" out "$here/../lean/SevenColors"
}
[ $# -gt 0 ] || set -- nine ten eleven
pids=; for s; do (one "$s") & pids="$pids $!"; done
bad=0; for p in $pids; do wait "$p" || bad=1; done
exit $bad
