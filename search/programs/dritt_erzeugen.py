#!/usr/bin/env python3
# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
"""Uebersetzt die Ausgabe von dritt_erzeugen.cpp in DrittCodes.lean, DrittBaum<X>.lean und DrittBaum.lean.
Aufruf: dritt_erzeugen.py baum.txt Zielordner"""
import os, sys
TEIL, LISTE = 260000, 24000   # Zeichen je Modul und je Datenliste
def zahl(n): return hex(n) if n > 999 else str(n)
def strom(tok):
    s = p = 0
    for t in tok:
        n, v = map(int, t.split(':'))
        assert 0 <= v < 1 << n
        s |= v << p; p += n
    return s | 1 << p
def code(z):
    n, it = z[:6], z[6:]
    assert max(n) < 64 and sum(n) == len(it)
    x, f = 0, 1
    for k, v in enumerate(it):
        w = 121 if k < sum(n[:4]) else 14641
        assert v < w
        x += v * f; f *= w
    return sum(a << 6 * i for i, a in enumerate(n)) | x << 36
def baum(l): return '.b %s 0' % zahl(l[0]) if len(l) == 1 else '.k (%s) (%s)' % (baum(l[0::2]), baum(l[1::2]))
def umbruch(worte, ein='  '):
    out, z = [], ein
    for w in worte:
        if len(z) + len(w) > 99 and z.strip(): out.append(z.rstrip()); z = ein
        z += w + ' '
    return '\n'.join(out + [z.rstrip()])
def main(quelle, ziel):
    C, D = [], []
    for z in open(quelle):
        t = z.split()
        if t[0] == 'P': C.append(code(list(map(int, t[1:]))))
        else: D.append(strom(t[1:]))
    assert len(C) == len(D) and C[-1] == 0
    k = 1
    while k < len(C): k *= 2
    voll = C + [0] * (k - len(C))
    d = max(1, k // 1024)
    def oben(l): return 'codes%d' % l[0] if len(l) == 1 else '.k (%s) (%s)' % (oben(l[0::2]), oben(l[1::2]))
    s = 'import DrittKopf\n\n/-! The patterns, ERZEUGT von dritt_erzeugen.py. -/\n\nnamespace Kern.Elfer\nopen Zehner (Tab)\n\nset_option maxRecDepth 100000\nset_option Elab.async false\n\n'
    for r in range(d): s += 'def codes%d : Tab :=\n%s\n\n' % (r, umbruch(baum(voll[r::d]).split(' ')))
    s += '/-- Pattern `j` is entry `j`. -/\ndef codes : Tab :=\n%s\n\nend Kern.Elfer\n' % umbruch(oben(list(range(d))).split(' '))
    open(os.path.join(ziel, 'DrittCodes.lean'), 'w').write(s)
    listen, i = [], 0
    while i < len(D):
        j, l = i, 0
        while j < len(D) and (j == i or l + len(hex(D[j])) < LISTE): l += len(hex(D[j])) + 2; j += 1
        listen.append((i, D[i:j], l)); i = j
    module, i = [], 0
    while i < len(listen):
        j, l = i, 0
        while j < len(listen) and (j == i or l + listen[j][2] < TEIL): l += listen[j][2]; j += 1
        module.append(range(i, j)); i = j
    namen = ['DrittBaum' + chr(65 + a) for a in range(len(module))]
    for na, mo in zip(namen, module):
        s = 'import DrittCodes\n\n/-! Search trees, ERZEUGT von dritt_erzeugen.py. -/\n\nnamespace Kern.Elfer\n\nset_option Elab.async false\n'
        for i in mo:
            a, l, _ = listen[i]
            s += '\ndef daten%d : List Nat := [\n%s]\n\ntheorem gut%d : folge codes daten%d %d = true := by decide +kernel\n' % (i, umbruch([zahl(x) + ',' for x in l]).rstrip(','), i, i, a)
        open(os.path.join(ziel, na + '.lean'), 'w').write(s + '\nend Kern.Elfer\n')
    s = ''.join('import %s\n' % n for n in namen) + 'import DrittAlpha\n\n/-! # The search on eleven points, ERZEUGT von dritt_erzeugen.py -/\n\nnamespace Kern.Elfer\n\n/-- One list more, with its length evaluated. -/\ntheorem glied {C : Zehner.Tab} {l : List Nat} {r : List (List Nat)} {n k : Nat}\n    (h : folge C l n = true) (c : l.length = k) (g : kette C r (n + k)) : kette C (l :: r) n :=\n  ⟨h, c ▸ g⟩\n\n/-- All patterns are refuted. -/\ntheorem gesamt : kette codes [\n'
    m = len(listen)
    s += umbruch(['daten%d,' % i for i in range(m)]).rstrip(',') + '] 0 :=\n' + ''.join('  glied gut%d (k := %d) (by decide +kernel) <|\n' % (i, len(listen[i][1])) for i in range(m)) + '  trivial' + '\n\n'
    s += '/-- **No such colouring.** -/\ntheorem nicht_elf : Dritt.KeinElf := fun _ E =>\n  anfang E (by\n    have := kette_wahr (n := 0) (by simp) gesamt %d (by decide +kernel)\n    rwa [show Zehner.code codes %d = 0 by decide +kernel] at this)\n\nend Kern.Elfer\n' % (len(C) - 1, len(C) - 1)
    open(os.path.join(ziel, 'DrittBaum.lean'), 'w').write(s)
    print('Muster %d Listen %d Module %s Zeichen %d' % (len(C), m, ' '.join(namen), sum(len(hex(x)) for x in C + D)))
main(sys.argv[1], sys.argv[2])
