#!/bin/bash
# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
# Erzeugt alle Datenmodule Mehr9*.lean in diesem Ordner neu, feste Reihenfolge, unter einer Minute.
# Aufruf: [PY=Python mit highspy] bash mehr9_erzeugen.sh
# Von Hand geschrieben sind Mehr9Regel, Mehr9Stufe, Mehr9Graph und Mehr9.
set -eu; cd "$(dirname "$0")"; export PYTHONDONTWRITEBYTECODE=1
export MEHR9_DAT=$(mktemp -d); trap 'rm -rf "$MEHR9_DAT"' EXIT; M=$MEHR9_DAT
g++ -O2 -std=c++20 -o $M/erz mehr9_erzeugen.cpp; g++ -O2 -std=c++20 -o $M/erzg mehr9_graph.cpp
$M/erz -1 5 0 $M; $M/erz 0 3 2 $M; $M/erz 4 4 3 $M; $M/erz 5 5 3 $M
"${PY:-python3}" mehr9_graph.py
$M/erzg $M < $M/schritte.txt
python3 mehr9_erzeugen.py
