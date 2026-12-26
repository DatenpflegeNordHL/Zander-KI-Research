#!/usr/bin/env python3
# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
"""Erzeugt DrittTafel.lean: Tabellen der Zweier, Vierer, Fuenfer, Sechser und Neuner auf 11 Punkten."""
import itertools, os, sys
N = 11
def m(c): return sum(1 << i for i in c)
sets = lambda k: sorted(m(c) for c in itertools.combinations(range(N), k))
def teile(T, nur=None):
    return sum(1 << s for s in range(1 << N) if s & ~T == 0 and (nur is None or bin(s).count('1') == nur))
def baum(l):  # niedrigstes Bit zuerst
    return '.b %d %s' % l[0] if len(l) == 1 else '.k (%s) (%s)' % (baum(l[0::2]), baum(l[1::2]))
def tab(name, doc, l):
    k = 1
    while k < len(l): k *= 2
    l = l + [l[0]] * (k - len(l))
    s = baum([(a, hex(b) if b > 999 else str(b)) for a, b in l])
    out, z = [], '  '
    for w in s.split(' '):
        if len(z) + len(w) > 98 and z.strip(): out.append(z.rstrip()); z = '    '
        z += w + ' '
    out.append(z.rstrip())
    return '/-- %s -/\ndef %s : Tab :=\n%s\n' % (doc, name, '\n'.join(out))
def main(ziel):
    paare = [1 << i | 1 << j for j in range(N) for i in range(j)]
    t = ['import ZehnBaum\n\n/-! # Tables for eleven points, ERZEUGT von dritt_erzeugen_tafel.py\n\nA set of points is its bit pattern `m < 2048`.  Bit `m` of a table entry stands for the set `m`. -/\n',
         'namespace Kern.Elfer\nopen Zehner (Tab)\n\nset_option maxRecDepth 100000\n',
         '/-- All pairs. -/\ndef zweier : Nat :=\n  %s\n' % hex(sum(1 << p for p in paare)),
         tab('paarT', 'The pairs `m`, each with `2^m`.', [(p, 1 << p) for p in paare]),
         tab('sternT', 'The pairs of a point with the points below nine.', [(v, sum(1 << (1 << v | 1 << i) for i in range(9) if i != v)) for v in range(N)]),
         tab('viererT', 'The four-sets, each with its pairs.', [(s, teile(s, 2)) for s in sets(4)]),
         tab('fuenferT', 'The five-sets, each with its pairs.', [(s, teile(s, 2)) for s in sets(5)]),
         tab('sechserT', 'The six-sets, each with its subsets.', [(s, teile(s)) for s in sets(6)]),
         tab('neunerT', 'The nine-sets, each with its subsets.', [(s, teile(s)) for s in sets(9)]),
         'end Kern.Elfer\n']
    open(os.path.join(ziel, 'DrittTafel.lean'), 'w').write('\n'.join(t))
if __name__ == '__main__': main(sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__)))
