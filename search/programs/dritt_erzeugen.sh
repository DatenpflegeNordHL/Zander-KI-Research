#!/bin/bash
# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
# Erzeugt DrittTafel, DrittCodes, DrittBaumA bis E und DrittBaum neu, wenige Minuten, ein Kern.
# Aufruf: bash dritt_erzeugen.sh [Zielordner]   (Vorgabe: dieser Ordner)
# Alle übrigen Dritt*.lean sind von Hand geschrieben.
set -eu; cd "$(dirname "$0")"; export PYTHONDONTWRITEBYTECODE=1
Z=${1:-.}; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
g++ -O3 -mpopcnt -o "$T/suche" dritt_erzeugen.cpp
"$T/suche" zit=6 zb=5 aus="$T/baum.txt" > "$T/log" || { tail -5 "$T/log" >&2; exit 1; }
python3 dritt_erzeugen_tafel.py "$Z"
python3 dritt_erzeugen.py "$T/baum.txt" "$Z"
