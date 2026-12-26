#!/usr/bin/env python3
# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
"""Erzeugt die Datenmodule Mehr9*.lean aus den Ausgaben von mehr9_erzeugen.cpp (Ordner MEHR9_DAT).
Reihenfolge: mehr9_erzeugen (Baeume), mehr9_graph.py (Zertifikate je C-Graph), dieses Skript."""
import os,sys,json
from itertools import combinations as K
H=os.path.dirname(os.path.abspath(__file__));D=os.environ['MEHR9_DAT']+'/'
P=[(i,j) for j in range(1,9) for i in range(j)];IX={}
for e,(i,j) in enumerate(P): IX[i,j]=IX[j,i]=e
def innen(m): return sum(1<<e for e,(i,j) in enumerate(P) if m>>i&1 and m>>j&1)
SM=[m for m in range(512) if bin(m).count('1')==6]
def feld(l,b): return hex(sum(x<<(b*i) for i,x in enumerate(l)))
KON={'@SECHS@':feld([innen(m) for m in SM],36),'@PUNKTE@':feld(SM,9),'@ENDEN@':feld([9*0+i+16*j for i,j in P],8),
 '@INDEX@':feld([IX.get((x,y),63) for x in range(9) for y in range(9)],6),'@EFX@':hex(innen(0x3f)),'@EFY@':hex(innen(0x5f)),'@E7@':hex(innen(0x7f)),'@E8@':hex(innen(0xff))}
def baum(L):
    if len(L)==1: return f'(.b {L[0][0]} {L[0][1]})'
    return '(.k '+baum(L[::2])+'\n '+baum(L[1::2])+')'
def lies(f): return [l.split() for l in open(D+f+'.txt')]
def hexe(x):
    return x
def tafel(name,Z,doc): return f'/-- {doc} -/\ndef {name} : Zehner.Tab :=\n {baum(Z)}\n\n'
def main():
    k=open(H+'/mehr9_kopf.txt').read()
    for a,b in KON.items(): k=k.replace(a,b)
    k+='\n/-! ### Muster -/\n\n'
    k+=tafel('tW',lies('W_w'),'Colourings of the first four pairs.')
    k+=tafel('tF',lies('F_w'),'Classes of five points.')
    for c in '045':
        k+=tafel('tS'+c,lies('S_'+c),f'Classes of seven points, case {c}.')
        k+=tafel('tA'+c,lies('A_'+c),f'Classes of eight points, case {c}.')
    k+=tafel('tN',lies('N_5'),'The exception.')+'end\nend Kern.Neuner\n'
    open(H+'/Mehr9Kopf.lean','w').write(k)
    k=open(H+'/mehr9_gkopf.txt').read()
    T7=[sum(1<<t for t,m in enumerate(SM) if not m>>i&1 and not m>>j&1) for i,j in P]
    k=k.replace('@SIEBEN@',feld([innen(511&~(1<<i)&~(1<<j)) for i,j in P],36)).replace('@TEILE@',feld(T7,84)).replace('@NICHTS@',feld([1<<84]*16,96))
    open(H+'/Mehr9GKopf.lean','w').write(k)
    # Aufgaben: Name, Datei, Tafel, Zitattafel, Zitatzahl, n (Kanten der Zitatmuster), m (Kanten der Muster), Parameter, frei
    A=[('V','V_w','(.b 0 0)','tW',len(lies('W_w')),4,0,'pW'),('W','W_w','tW','tF',70,10,4,'pW')]
    for c in '045':
        A+=[('F'+c,'F_'+c,'tF','tS'+c,len(lies('S_'+c)),21,10,'pF'+c),('S'+c,'S_'+c,'tS'+c,'tA'+c,len(lies('A_'+c)),28,21,'pS'+c),
            ('A'+c,'A_'+c,'tA'+c,'tN',1,36,28,'pA'+c)]
    st=[]
    for n,f,T,C,cz,cn,m,p in A:
        Z=lies(f);i=0;t=0
        while i<len(Z):
            w=0;j=i
            while j<len(Z) and w<GR: w+=int(Z[j][3])+3*int(Z[j][4])+2;j+=1
            s=f'def d{n}_{t} : List Nat := [\n  '+',\n  '.join(z[2] for z in Z[i:j])+']\n\n'
            s+=f'theorem g{n}_{t} : folge {T} {C} {cz} {cn} {m} {p} d{n}_{t} {i} = true := by decide +kernel\n'
            st.append((w,s,n,t,i,j));i=j;t+=1
    mod=[[] for _ in range(MODS)]
    for x in sorted(st,key=lambda x:(-x[0],x[2],x[3])): min(mod,key=lambda l:(sum(y[0] for y in l),mod.index(l))).append(x)
    for q,l in enumerate(mod):
        l.sort(key=lambda x:(x[2],x[3]))
        open(H+f'/Mehr9Baum{chr(65+q)}.lean','w').write('import Mehr9Kopf\n\n/-! Trees for the mixed seven-sets, part '+chr(65+q)+'.  Written by mehr9_erzeugen.py. -/\n\nnamespace Kern.Neuner\nset_option Elab.async false\nset_option maxRecDepth 100000\n\n'+'\n'.join(x[1] for x in l)+'\nend Kern.Neuner\n')
        print(chr(65+q),sum(x[0] for x in l),len(l))
    v=''.join(f'import Mehr9Baum{chr(65+q)}\n' for q in range(MODS))+'import Mehr9Regel\n\n/-! The parts put together.  Written by mehr9_erzeugen.py. -/\n\nnamespace Kern.Neuner\n\n'
    for n,f,T,C,cz,cn,m,p in A:
        t=sorted((x[3],x[4],x[5]) for x in st if x[2]==n);N=t[-1][2]
        v+=f'theorem weg{n} : ∀ j < {N}, Weg {T} {C} {cz} {cn} {m} {p} j := by\n  intro j h\n'
        for q,i,j in t[:-1]: v+=f'  by_cases h{q} : j < {j}\n  · exact folge_wahr (by decide) (by decide) g{n}_{q} {j} (by decide +kernel) j h{q} (by omega)\n'
        q,i,j=t[-1];v+=f'  exact folge_wahr (by decide) (by decide) g{n}_{q} {j} (by decide +kernel) j h (by omega)\n\n'
    open(H+'/Mehr9Alle.lean','w').write(v+'end Kern.Neuner\n')
    graph()
    for x in sorted(st,key=lambda x:(x[2],x[3])): print(x[2],x[3],x[4],x[5],x[0])
def graph():
    """Teil mit festem C-Graphen"""
    J=json.load(open(D+'graph.json'));S=[(A,s) for A in J['A'] for s in A['schritte']];X=hex
    t='import Mehr9GKopf\n\n/-! States for the trees with a fixed graph.  Written by mehr9_erzeugen.py. -/\n\nnamespace Kern.Neuner\nset_option maxRecDepth 100000\n\n'
    st=[]
    for A,s in S:
        n=s['nr'];Z=lies(f'Y_{n}');t+=tafel(f'tY{n}',Z,f'Graph {X(A["G"])}, six-set {s["t"]}.');i=q=0
        while i<len(Z):
            w=0;j=i
            while j<len(Z) and w<GR: w+=int(Z[j][3]);j+=1
            c=f'def dY{n}_{q} : List Nat := [\n  '+',\n  '.join(z[2] for z in Z[i:j])+']\n\n'
            c+=f'theorem gY{n}_{q} : stueck tY{n} {X(A["G"])} {X(s["p"])} {s["t"]} dY{n}_{q} {i} = true := by decide +kernel\n'
            st.append((w,c,n,q,i,j));i=j;q+=1
    open(H+'/Mehr9GTafel.lean','w').write(t+'end Kern.Neuner\n')
    mod=[[] for _ in range(MODG)]
    for x in sorted(st,key=lambda x:(-x[0],x[2],x[3])): min(mod,key=lambda l:(sum(y[0] for y in l),mod.index(l))).append(x)
    for q,l in enumerate(mod):
        l.sort(key=lambda x:(x[2],x[3]));b=chr(65+MODS+q)
        open(H+f'/Mehr9Baum{b}.lean','w').write('import Mehr9GTafel\n\n/-! Trees with a fixed graph, part '+b+'.  Written by mehr9_erzeugen.py. -/\n\nnamespace Kern.Neuner\nset_option Elab.async false\nset_option maxRecDepth 100000\n\n'+'\n'.join(x[1] for x in l)+'\nend Kern.Neuner\n')
        print(b,sum(x[0] for x in l),len(l))
    e=''.join(f'import Mehr9Baum{chr(65+MODS+q)}\n' for q in range(MODG))+'import Mehr9Graph\n\n/-! Every graph of colour 2 is excluded.  Written by mehr9_erzeugen.py. -/\n\nnamespace Kern.Neuner\nset_option maxRecDepth 100000\n\n'
    P2=lambda l:'['+', '.join(f'({a}, {b})' for a,b in l)+']'
    for A in J['A']:
        G=X(A['G']);n=f'{A["k"]}_{A["i"]}';E=X(sum(z<<(96*j) for j,z in enumerate(A['ziele']+[1<<84]*(16-len(A['ziele'])))))
        for s in A['schritte']:
            m=s['nr'];Z=lies(f'Y_{m}');N=len(Z);y=sorted((x[3],x[4],x[5]) for x in st if x[2]==m)
            vor='by\n  rw [show ('+X(s['p'])+' : ℕ) = grund '+G+' by decide +kernel]\n  exact grund_wahr' if s is A['schritte'][0] else f'gross{m-1}'
            e+=f'theorem gross{m}_vor : Gross {G} {X(s["p"])} := {vor}\n\n'
            e+=f'theorem gross{m} : Gross {G} {X(s["p2"])} := by\n  refine bahn_wahr (t := {s["t"]}) (l := {P2(s["bahn"])}) gross{m}_vor (oben_wahr (Z := tY{m}) (cz := {N})\n    (x := {open(D+f"O_{m}.txt").read().strip()})\n    (by decide) gross{m}_vor (by decide +kernel) ?_) (by decide +kernel) (by decide +kernel)\n  intro j h\n'
            for q,i,j in y[:-1]: e+=f'  by_cases h{q} : j < {j}\n  · exact stueck_wahr (by decide) gross{m}_vor gY{m}_{q} {j} (by decide +kernel) j h{q} (by omega)\n'
            q,i,j=y[-1];e+=f'  exact stueck_wahr (by decide) gross{m}_vor gY{m}_{q} {j} (by decide +kernel) j h (by omega)\n\n'
        W=[f'({k}, {P2(v)}, {P2(l)})' for k,v,l in A['gew']]
        if A['schritte']:
            k,v,l=A['gew'][0];e+=f'theorem fertig{n} : Fertig {G} :=\n  fertig_schwer (E := {E})\n    (x := {A["kenn"]})\n    (κ := {k}) (ν := {P2(v)})\n    (l := {P2(l)}) (by decide) (by decide +kernel) (by decide +kernel) gross{m} (by decide +kernel)\n\n'
        else: e+=f'theorem fertig{n} : Fertig {G} :=\n  fertig_leicht (E := {E})\n    (x := {A["kenn"]})\n    ['+',\n    '.join(W)+'] (by decide) (by decide +kernel) (by decide +kernel)\n\n'
    L=J['L']
    for k in range(6): e+=f'def graphen{k} : List ℕ := ['+', '.join(X(x) for x in L[k])+']\n\n'
    e+='theorem alle0 : Alle 0 graphen0 := alle_null\n\n'
    for k in range(5): e+=f'theorem alle{k+1} : Alle {k+1} graphen{k+1} := alle_weiter alle{k} [\n  '+',\n  '.join(P2(z) for z in J['U'][k])+'] (by decide +kernel) (by decide +kernel)\n\n'
    for k in range(6): e+=f'theorem fertigen{k} : ∀ G ∈ graphen{k}, Fertig G := by\n  simp only [graphen{k}, List.forall_mem_cons]\n  exact ⟨'+', '.join(f'fertig{k}_{i}' for i in range(len(L[k])))+', by simp⟩\n\n'
    e+="""/-- Two colours with at least 13 pairs each on nine points: only the exception. -/
theorem neun_ausnahme {g : Farbung} (N : Neu g) : Ausnahme g := by
  have c := N.c
  obtain h | h | h | h | h | h : zahl g 2 voll = 0 ∨ zahl g 2 voll = 1 ∨ zahl g 2 voll = 2 ∨
    zahl g 2 voll = 3 ∨ zahl g 2 voll = 4 ∨ zahl g 2 voll = 5 := by omega
  exacts [fertig_alle alle0 fertigen0 N h, fertig_alle alle1 fertigen1 N h, fertig_alle alle2 fertigen2 N h,
    fertig_alle alle3 fertigen3 N h, fertig_alle alle4 fertigen4 N h, fertig_alle alle5 fertigen5 N h]

end Kern.Neuner
"""
    import textwrap
    e='\n'.join(y for x in e.split('\n') for y in ([x] if len(x)<=100 or '0x' in x and len(x.split())<4 else textwrap.wrap(x.strip().replace('decide +kernel','decide~+kernel'),98,initial_indent=x[:len(x)-len(x.lstrip())],subsequent_indent=x[:len(x)-len(x.lstrip())]+'  ',break_long_words=False,break_on_hyphens=False)))
    open(H+'/Mehr9Ende.lean','w').write(e.replace('decide~+kernel','decide +kernel'))
GR=2500;MODS=8;MODG=10
if __name__=='__main__': main()
