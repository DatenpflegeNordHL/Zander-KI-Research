# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
"""Erzeugt ZehnKopf.lean, ZehnBaumA bis C und ZehnBaum.lean, die Suchbaeume zu Zehn.lean.

Aufruf:  python3 zehn_erzeugen.py [Zielordner]     (etwa zwei Minuten, braucht c++ mit C++17)
Die Baeume sind nach geschaetzter Kernelzeit auf drei gleichzeitig baubare Module verteilt.

Das C++-Programm sucht die Baeume, dieses Skript setzt sie mit dem Pruefer in eine Lean-Datei.
Der Beweis haengt weder vom Suchprogramm noch von diesem Skript ab: Der Kernel prueft die Daten,
Zehn.lean beweist den Pruefer.  Das Ergebnis ist ohne Zufall wiederholbar."""
import re
import subprocess
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

# Preisgrenzen der Suche: Vierer je Blatt, neues Muster, Zaehlblatt
GRENZEN = ('20', '20', '10')

KOPF = r'''/-! Suchbäume für den Zehnertest und ihr Prüfer.  ERZEUGT von zehn_erzeugen.py, nicht von Hand
ändern.  Die Korrektheit des Prüfers steht in Zehn.lean, die Herkunft der Daten geht nicht ein.

Punkte sind 0 bis 9, eine Punktmenge ist ihr Bitmuster `m < 1024`.  Ein Zustand sind drei Zahlen
`h0 h1 h2`: Bit `m` in `hr` heißt, dass die Menge `m` (ein Paar oder ein Vierer) Farbe `r` hat.
Farbe 2 ist die Farbe ohne Paare.  Ein Muster ist eine vollständige Paarfärbung der ersten `k`
Punkte.  Alle Muster werden der Reihe nach ausgeschlossen, das letzte ist der einzelne Punkt.

Die Daten eines Musters sind eine Bitfolge, niedrigstes Bit zuerst.  Marke (3 Bit):
1 verzweigt nach der Farbe des Paars aus Punkt `i` und dem neuen Punkt,
2 und 3 verzweigen nach der Farbe eines Vierers mit sechs Paaren der Farbe 0 oder 1,
4 nennt einen Neuner, auf dem alle drei Farben gesperrt sind, je Farbe mit erzwungenen Sechsern,
5 und 6 schließen einen Neuner durch Zählen aus,
7 führt auf ein früheres Muster zurück. -/

namespace Kern.Zehner

/-- A table.  A leaf has a set `m` and a second number belonging to it. -/
inductive Tab
  | b (m U : Nat)
  | k (l r : Tab)

/-! The functions are written with recursors, because the kernel evaluates them faster this way.
Their equations are in Zehn.lean. -/

/-- If `b` then `t` else `f`. -/
local notation "wenn[" β "] " b:max t:max f:max => @Bool.rec (fun _ => β) f t b
local notation "falls " b:max t:max " sonst " f => @Bool.rec (fun _ => Nat) f t b

/-- `f x`.  The kernel evaluates `x` once, before it enters `f`. -/
noncomputable def mit {β : Type} (x : Nat) (f : Nat → β) : β :=
  @Nat.rec (fun _ => β) (f 0) (fun p _ => f (Nat.succ p)) x

def bit (m i : Nat) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 i)) 2) 1

/-- Entry number `i`, the lowest bit decides first. -/
noncomputable def hol {β : Type} (t : Tab) : Nat → (Nat → Nat → β) → β :=
  @Tab.rec (fun _ => Nat → (Nat → Nat → β) → β) (fun m U _ f => f m U)
    (fun _ _ l r i f => @Nat.rec (fun _ => β) (l (Nat.div i 2) f) (fun _ _ => r (Nat.div i 2) f)
      (Nat.mod i 2)) t

/-- All pairs. -/
def zweier : Nat :=
  @ZWEIER@

/-- At least `k` bits. -/
noncomputable def mind (k : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true) (fun _ r x =>
    @Nat.rec (fun _ => Bool) false (fun p _ => r (Nat.land (Nat.succ p) p)) x) k

/-- Number of bits, cut off at the first argument. -/
noncomputable def pop (k : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => 0) (fun _ r x =>
    @Nat.rec (fun _ => Nat) 0 (fun p _ => Nat.succ (r (Nat.land (Nat.succ p) p))) x) k

/-- The four-sets, each with its six pairs. -/
def viererT : Tab :=
  @VT@

/-- The six-sets, each with all its subsets. -/
def sechserT : Tab :=
  @ST@

/-- The nine-sets, each with all its subsets. -/
def neunerT : Tab :=
  @NT@

/-- All pairs of `P` are in `h`. -/
def mono (h P : Nat) : Bool := Nat.beq (Nat.land h P) P

/-- `c` further six-sets below `W` in which the two other colours are blocked, then six hits. -/
noncomputable def gruppe (hs ht W c : Nat) : Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Bool) (fun _ x => mind 6 x) (fun _ r y x =>
    hol sechserT (Nat.mod y 256) fun T U =>
      wenn[Bool] (bit W T) (wenn[Bool] (mind 6 (Nat.land hs U)) (wenn[Bool] (mind 6 (Nat.land ht U))
        (mit (Nat.div y 256) fun y => mit (Nat.lor (Nat.xor x (Nat.land x U)) (Nat.pow 2 T)) fun x =>
          r y x) false) false) false) c

def rest (y : Nat) : Nat := Nat.div (Nat.div y 8) (Nat.pow 256 (Nat.mod y 8))

noncomputable def blatt (W h0 h1 h2 y : Nat) : Nat :=
  wenn[Nat] (gruppe h1 h2 W (Nat.mod y 8) (Nat.div y 8) (Nat.land h0 W))
    (mit (rest y) fun y => wenn[Nat]
      (gruppe h0 h2 W (Nat.mod y 8) (Nat.div y 8) (Nat.land h1 W))
      (mit (rest y) fun y => wenn[Nat]
        (gruppe h0 h1 W (Nat.mod y 8) (Nat.div y 8) (Nat.land h2 W)) (rest y) 0) 0) 0

/-- Four-sets with six pairs in `h`, added to `a`. -/
noncomputable def quads (h : Nat) (t : Tab) : Nat → Nat :=
  @Tab.rec (fun _ => Nat → Nat) (fun m P a => wenn[Nat] (mono h P) (Nat.lor a (Nat.pow 2 m)) a)
    (fun _ _ l r a => mit (l a) r) t

/-- What the six-set `T` with subsets `U` contributes; `e` further hits of `hr` are possible. -/
noncomputable def gewicht (hx hs L W e c T U : Nat) : Nat :=
  wenn[Nat] (bit W T) (wenn[Nat] (mind 6 (Nat.land hx U)) (wenn[Nat] (mind 6 (Nat.land hs U)) c
    (mit (Nat.sub (pop 16 (Nat.land L U)) 5) fun a =>
      wenn[Nat] (Nat.ble a e) (wenn[Nat] (Nat.ble a c) a c) c)) 0) 0

noncomputable def summe (hx hs L W e c : Nat) (t : Tab) : Nat → Nat :=
  @Tab.rec (fun _ => Nat → Nat) (fun T U a => Nat.add a (gewicht hx hs L W e c T U))
    (fun _ _ l r a => mit (l a) r) t

/-- Counting: `hr` is blocked below `W`, given that `hx` is.  `hs` is the third colour. -/
noncomputable def zaehl (hx hs hr W c : Nat) : Bool :=
  wenn[Bool] (mind 6 (Nat.land hr W)) true
    (mit (quads hx viererT 0) fun Q => mit (Nat.lor (Nat.land hs zweier) (Nat.xor Q (Nat.land Q hr)))
      fun L => mit (Nat.sub 5 (pop 6 (Nat.land hr W))) fun e =>
        Nat.blt (Nat.add (Nat.mul 10 e) (Nat.mul 5 c)) (summe hx hs L W e c sechserT 0))

noncomputable def zblatt (hx hy hz W c : Nat) : Bool :=
  wenn[Bool] (mind 6 (Nat.land hx W)) (wenn[Bool] (zaehl hx hy hz W c) (zaehl hx hz hy W c) false)
    false

/-- Pairs `(i, j)` of a pattern in the order of its bits. -/
def paarL : List (Nat × Nat) := [
@PL@]

/-- The first `n` pairs with the bits of `b`. -/
def kanten : Nat → Nat → List (Nat × Nat) → List (Bool × Nat × Nat)
  | 0, _, _ => []
  | _+1, _, [] => []
  | n+1, b, p :: l => (Nat.beq (Nat.mod b 2) 1, p.1, p.2) :: kanten n (Nat.div b 2) l

/-- The pattern with code `16*b+k`. -/
def muster (c : Nat) : List (Bool × Nat × Nat) :=
  kanten (Nat.div (Nat.mul (Nat.mod c 16) (Nat.sub (Nat.mod c 16) 1)) 2) (Nat.div c 16) paarL

def paar (i j : Nat) : Nat := Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)

/-- The pairs of colour `a`. -/
def anfang (a : Bool) : List (Bool × Nat × Nat) → Nat
  | [] => 0
  | (b, i, j) :: l =>
    cond (cond a b (not b)) (Nat.lor (anfang a l) (Nat.pow 2 (paar i j))) (anfang a l)

def stelle (q i : Nat) : Nat := Nat.mod (Nat.div q (Nat.pow 16 i)) 16

/-- `q` lists all numbers below ten. -/
def umb (q : Nat) : Bool :=
  Nat.beq (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.pow 2 (stelle q 0)) (Nat.pow 2 (stelle q 1)))
    (Nat.lor (Nat.pow 2 (stelle q 2)) (Nat.pow 2 (stelle q 3))))
    (Nat.lor (Nat.lor (Nat.pow 2 (stelle q 4)) (Nat.pow 2 (stelle q 5)))
    (Nat.lor (Nat.pow 2 (stelle q 6)) (Nat.pow 2 (stelle q 7)))))
    (Nat.lor (Nat.pow 2 (stelle q 8)) (Nat.pow 2 (stelle q 9)))) 1023

/-- The pairs, renamed by `q`, are in `h1` or `h0`. -/
noncomputable def liegt (q h0 h1 : Nat) (l : List (Bool × Nat × Nat)) : Bool :=
  @List.rec _ (fun _ => Bool) true (fun p _ r =>
    wenn[Bool] (bit (wenn[Nat] (p.1) h1 h0) (paar (stelle q p.2.1) (stelle q p.2.2))) r false) l

/-- Pattern `j` occurs, renamed by `q`, with the colours exchanged if `f = 1`. -/
noncomputable def zitat (C : Tab) (n f j q h0 h1 : Nat) : Bool :=
  wenn[Bool] (Nat.blt j n) (wenn[Bool] (umb q) (hol C j fun c _ => wenn[Bool] (Nat.beq f 0)
    (liegt q h0 h1 (muster c)) (liegt q h1 h0 (muster c))) false) false

/-- One step of `lauf`. -/
noncomputable def schritt (C : Tab) (n v : Nat) (r : Nat → Nat → Nat → Nat → Nat)
    (x h0 h1 h2 : Nat) : Nat :=
  mit (Nat.mod x 8) fun t => mit (Nat.div x 8) fun y =>
  falls (Nat.beq t 4)
    (hol neunerT (Nat.mod y 16) fun _ W => mit (Nat.div y 16) fun z => blatt W h0 h1 h2 z) sonst
  falls (Nat.beq t 1)
    (mit (Nat.mod y 16) fun i => wenn[Nat] (Nat.blt i v)
      (mit (Nat.div y 16) fun z => mit (Nat.pow 2 (paar i v)) fun b => mit (Nat.lor h0 b) fun k0 =>
        mit (Nat.lor h1 b) fun k1 => mit (r z k0 h1 h2) fun z => r z h0 k1 h2) 0) sonst
  falls (Nat.beq t 2)
    (hol viererT (Nat.mod y 256) fun m P => wenn[Nat] (mono h0 P)
      (mit (Nat.div y 256) fun z => mit (Nat.lor h1 (Nat.pow 2 m)) fun k1 =>
        mit (Nat.lor h2 (Nat.pow 2 m)) fun k2 => mit (r z h0 k1 h2) fun z => r z h0 h1 k2) 0) sonst
  falls (Nat.beq t 7)
    (mit (Nat.mod (Nat.div y 2) 1024) fun j => mit (Nat.div y 2048) fun z =>
      mit (Nat.mod z (Nat.pow 16 10)) fun q =>
      wenn[Nat] (zitat C n (Nat.mod y 2) j q h0 h1) (Nat.div z (Nat.pow 16 10)) 0) sonst
  falls (Nat.beq t 5)
    (hol neunerT (Nat.mod y 16) fun _ W => mit (Nat.mod (Nat.div y 16) 64) fun c =>
      wenn[Nat] (zblatt h0 h1 h2 W c) (Nat.div y 1024) 0) sonst
  falls (Nat.beq t 3)
    (hol viererT (Nat.mod y 256) fun m P => wenn[Nat] (mono h1 P)
      (mit (Nat.div y 256) fun z => mit (Nat.lor h0 (Nat.pow 2 m)) fun k0 =>
        mit (Nat.lor h2 (Nat.pow 2 m)) fun k2 => mit (r z k0 h1 h2) fun z => r z h0 h1 k2) 0) sonst
  falls (Nat.beq t 6)
    (hol neunerT (Nat.mod y 16) fun _ W => mit (Nat.mod (Nat.div y 16) 64) fun c =>
      wenn[Nat] (zblatt h1 h0 h2 W c) (Nat.div y 1024) 0) sonst 0

/-- Reads one tree of depth at most `d` with new point `v`, using the patterns before `n`.  Zero
means failure, else the remaining data. -/
noncomputable def lauf (C : Tab) (n v d : Nat) : Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ => 0)
    (fun _ r => schritt C n v r) d

/-- The data `x` refute pattern `n`. -/
noncomputable def ok (C : Tab) (n x : Nat) : Bool :=
  hol C n fun c _ => mit (Nat.mod c 16) fun v => mit (anfang false (muster c)) fun h0 =>
    mit (anfang true (muster c)) fun h1 =>
    wenn[Bool] (Nat.blt v 10) (Nat.blt 0 (lauf C n v 100 x h0 h1 0)) false

/-- The data in the list refute the patterns from `n` on. -/
noncomputable def folge (C : Tab) (l : List Nat) : Nat → Bool :=
  @List.rec _ (fun _ => Nat → Bool) (fun _ => true)
    (fun x _ r n => wenn[Bool] (ok C n x) (mit (Nat.succ n) r) false) l

/-- The lists refute the patterns from `n` on, one list after the other. -/
def kette (C : Tab) : List (List Nat) → Nat → Prop
  | [], _ => True
  | l :: r, n => folge C l n = true ∧ kette C r (n + l.length)

/-- The number of the last pattern, a single point. -/
def letztes : Tab → Nat
  | .b _ _ => 0
  | .k l r => letztes l + letztes r + 1

set_option Elab.async false

'''

SUCHE = r'''// Beweissuche fuer den Zehnertest. Ausgabe: je Muster "k b hexdaten"
#include <bits/stdc++.h>
using namespace std; typedef vector<int> G; // G[i] = Nachbarn von i in der Farbe 1
#define pc __builtin_popcount
int B(const G&g,int m){int s=0;for(int i=0;i<(int)g.size();i++)if(m>>i&1)s+=pc(g[i]&m);return s/2;}
typedef vector<bool> Bits; // niedrigstes Bit zuerst
void put(Bits&b,long x,int n){for(int i=0;i<n;i++)b.push_back(x>>i&1);}
void cat(Bits&a,const Bits&b){a.insert(a.end(),b.begin(),b.end());}
vector<int> F4,F6;int ix[1024];
// groesste Antikette (Dilworth, Koenig)
vector<int> antich(const vector<int>&V){int n=V.size();auto lt=[&](int i,int j){return V[i]!=V[j]&&!(V[i]&~V[j]);};vector<int>mt(n,-1),ml(n,-1);
 for(int i=0;i<n;i++){vector<char>vis(n,0);function<bool(int)>go=[&](int u){for(int j=0;j<n;j++)if(!vis[j]&&lt(u,j)){vis[j]=1;if(mt[j]<0||go(mt[j])){mt[j]=u;ml[u]=j;return true;}}return false;};go(i);}
 vector<char>zl(n,0),zr(n,0);function<void(int)>w=[&](int u){zl[u]=1;for(int j=0;j<n;j++)if(!zr[j]&&lt(u,j)){zr[j]=1;if(mt[j]>=0&&!zl[mt[j]])w(mt[j]);}};
 for(int i=0;i<n;i++)if(ml[i]<0&&!zl[i])w(i);vector<int>r;for(int i=0;i<n;i++)if(zl[i]&&!zr[i])r.push_back(V[i]);return r;}
G canon1(const G&g){int n=g.size();vector<long long>c(n);for(int i=0;i<n;i++)c[i]=pc(g[i]);
 for(int r=0;r<3;r++){vector<long long>d(n);for(int i=0;i<n;i++){unsigned long long s=0;for(int j=0;j<n;j++)if(g[i]>>j&1){unsigned long long z=(unsigned long long)c[j]*1000003+77;z^=z>>13;z*=0x9E3779B97F4A7C15ULL;z^=z>>29;s+=z;}d[i]=(unsigned long long)c[i]*31337+s;}c=d;}
 vector<int>o(n);iota(o.begin(),o.end(),0);auto key=[&](int i){return make_pair(pc(g[i]),c[i]);};sort(o.begin(),o.end(),[&](int x,int y){return key(x)<key(y);});
 G best,cur(n);vector<int>p(n);vector<char>used(n,0);
 function<void(int)>go=[&](int i){if(i==n){if(best.empty()||cur<best)best=cur;return;}
  for(int x=0;x<n;x++)if(!used[x]&&key(x)==key(o[i])){int row=0;for(int j=0;j<i;j++)if(g[x]>>p[j]&1)row|=1<<j;
   cur[i]=row;if(!best.empty()){int cmp=0;for(int j=0;j<=i&&!cmp;j++)cmp=cur[j]-best[j];if(cmp>0)continue;}
   used[x]=1;p[i]=x;go(i+1);used[x]=0;}};go(0);
 G h(n);for(int i=0;i<n;i++){h[i]|=best[i];for(int j=0;j<i;j++)if(best[i]>>j&1)h[j]|=1<<i;}return h;}
G canon(const G&g){int n=g.size();G c=g;for(int i=0;i<n;i++)c[i]=((1<<n)-1)&~g[i]&~(1<<i);int b=B(g,(1<<n)-1),t=n*(n-1)/2;if(2*b<t)return canon1(g);if(2*b>t)return canon1(c);return min(canon1(g),canon1(c));}


struct St{int k;int adj[2][10];};
int ZK=10; // Preis eines Zaehlblatts
int M=20,KL=20;
struct R{int k;vector<int>four,mono,six;vector<vector<int>>in;vector<array<int,2>>pr;vector<int>col;vector<int>P[2];vector<int>Ws;int nodes,lim;int load[210][3];Bits out;
 R(const St&s){k=s.k;int full=(1<<k)-1;for(int x=0;x<2;x++)for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(s.adj[x][i]>>j&1)P[x].push_back(1<<i|1<<j);
  auto cnt=[&](int x,int m){int c=0;for(int i=0;i<k;i++)if(m>>i&1)c+=pc(s.adj[x][i]&m);return c/2;};
  for(int m=0;m<=full;m++)if(pc(m)==4)for(int x=0;x<2;x++)if(cnt(x,m)==6){four.push_back(m);mono.push_back(x);}
  for(int m=0;m<=full;m++)if(pc(m)==6){six.push_back(m);pr.push_back({cnt(0,m),cnt(1,m)});vector<int>v;for(int i=0;i<(int)four.size();i++)if(!(four[i]&~m))v.push_back(i);in.push_back(v);}
  col.assign(four.size(),0);if(k<10)Ws.push_back(9);else for(int v=0;v<10;v++)Ws.push_back(v);}
 int fc(int i){return col[i]==2?2:1-mono[i];}
 void loads(){for(int j=0;j<(int)six.size();j++){load[j][0]=pr[j][0];load[j][1]=pr[j][1];load[j][2]=0;for(int i:in[j])if(col[i])load[j][fc(i)]++;}}
 vector<int> hits(int W,int r){vector<int>V;if(r<2)for(int p:P[r])if(!(p>>W&1))V.push_back(p);for(int i=0;i<(int)four.size();i++)if(col[i]&&!(four[i]>>W&1)&&fc(i)==r)V.push_back(four[i]);return V;}
 int width(int W,int r,Bits*b){vector<int>V=hits(W,r),L=V;if(V.size()>=6){if(b)put(*b,0,3);return 6;}
   for(int j=0;j<(int)six.size();j++)if(!(six[j]>>W&1)&&load[j][(r+1)%3]>=6&&load[j][(r+2)%3]>=6)V.push_back(six[j]);
   if(V.size()<6)return V.size();vector<int>A=antich(V);if(!b)return min<int>(6,A.size());
   vector<int>T;for(int a:A)if(pc(a)==6)T.push_back(a);
   auto ok=[&](const vector<int>&T){int c=T.size();for(int l:L){bool f=true;for(int t:T)if(!(l&~t))f=false;c+=f;}return c>=6;};
   for(int i=0;i<(int)T.size();){auto U=T;U.erase(U.begin()+i);if(ok(U))T=U;else i++;}
   put(*b,T.size(),3);for(int t:T)put(*b,ix[t],8);return 6;}
 bool zaehl(int W,Bits*b){for(int x=0;x<2;x++){int y=1-x;int hx=hits(W,x).size();if(hx<6)continue;int h[3];h[y]=hits(W,y).size();h[2]=hits(W,2).size();
   vector<int>w[3];for(int r:{y,2}){int s=r==2?y:2;for(int j=0;j<(int)six.size();j++)if(!(six[j]>>W&1)&&load[j][x]>=6){int l=s<2?pr[j][s]:0;for(int i:in[j])if(mono[i]==x&&!(col[i]&&fc(i)==r))l++;
       if(load[j][s]>=6||(h[r]<6&&l>10-h[r]))w[r].push_back(99);else if(l>5)w[r].push_back(l-5);}}
   for(int c:{1,2,3,4,5,6,7,8,9,10,51}){bool ok=true;for(int r:{y,2})if(h[r]<6){int s=0;for(int v:w[r])s+=min(v,c);if(s<=10*(5-h[r])+5*c)ok=false;}
     if(ok){if(b){put(*b,5+x,3);put(*b,W,4);put(*b,c,6);}return true;}}}return false;}
 int tot(bool z,Bits*b=0){loads();for(int W:Ws){bool ok=true;for(int r=2;r>=0&&ok;r--)ok=width(W,r,0)>=6;if(ok){if(b){put(*b,4,3);put(*b,W,4);for(int r=0;r<3;r++)width(W,r,b);}return 1;}}
   if(z)for(int W:Ws)if(zaehl(W,b))return ZK;return 0;}
 double val(){loads();double z=0;for(int W:Ws){double s=0;int t=0;for(int r=0;r<3;r++){int w=width(W,r,0);t+=w;s+=1<<w;}if(t==18)return 1e6;z=max(z,s);}
   for(int j=0;j<(int)six.size();j++){int c=0;for(int r=0;r<3;r++)c+=min(6,load[j][r]);z+=pow(2,c-12);}return z;}
 int solve(int budget,Bits&b){if(++nodes>lim)return -2;Bits q;if(int t=tot(true,&q)){cat(b,q);return t;}if(budget<2)return -2;
  double best=-1;int bi=-1;
  for(int i=0;i<(int)four.size();i++)if(!col[i]){col[i]=1;double x=val();col[i]=2;double y=val();col[i]=0;double v=min(x,1e4)*min(y,1e4)+x+y;if(v>best){best=v;bi=i;}}
  if(bi<0)return -1;
  put(q,2+mono[bi],3);put(q,ix[four[bi]],8);
  col[bi]=1;int l=solve(budget-1,q);if(l<0){col[bi]=0;return l;}col[bi]=2;int r=solve(budget-l,q);col[bi]=0;if(r<0)return r;cat(b,q);return l+r;}
};
map<G,G> cc;const G&can(const G&g){auto it=cc.find(g);if(it!=cc.end())return it->second;return cc[g]=canon(g);}
G sub(const G&g,int U){G h;vector<int>p;for(int i=0;i<(int)g.size();i++)if(U>>i&1)p.push_back(i);for(int x:p){int r=0;for(int j=0;j<(int)p.size();j++)if(g[x]>>p[j]&1)r|=1<<j;h.push_back(r);}return h;}
map<G,int> L;set<int>sz;vector<pair<G,Bits>>order;map<int,array<long,4>>stat;int p3[11];
// Einbettung des Musters h in die Punkte U von t
bool einb(const G&h,const St&t,int U,int f,vector<int>&q){int i=q.size();if(i==(int)h.size())return true;
 for(int p=0;p<t.k;p++)if(U>>p&1&&find(q.begin(),q.end(),p)==q.end()){bool ok=true;for(int j=0;j<i&&ok;j++)ok=t.adj[(h[i]>>j&1)^f][p]>>q[j]&1;if(!ok)continue;q.push_back(p);if(einb(h,t,U,f,q))return true;q.pop_back();}return false;}
void zitat(const G&h,const St&t,int U,Bits&b){for(int f=0;f<2;f++){vector<int>q;if(einb(h,t,U,f,q)){for(int p=0;p<10;p++)if(find(q.begin(),q.end(),p)==q.end())q.push_back(p);put(b,7,3);put(b,f,1);put(b,L.at(h),10);for(int p:q)put(b,p,4);return;}}puts("EINBETTUNG FEHLT");exit(1);}
void refute(const G&g){int k=g.size();if(k>=10){puts("ZEHN OFFEN");exit(1);}
 int N=p3[k];const int INF=1<<28;vector<int>own(N,INF),num(N,0);vector<char>art(N,0);vector<vector<int>>by(k+1); // art 1 sofort, 2 Vierer
 vector<Bits>mk(N);
 auto st=[&](int s){St t;t.k=k+1;memset(t.adj,0,sizeof t.adj);for(int i=0;i<k;i++){t.adj[1][i]=g[i];t.adj[0][i]=((1<<k)-1)&~g[i]&~(1<<i);}for(int i=0;i<k;i++){int d=s/p3[i]%3;if(d){t.adj[d-1][i]|=1<<k;t.adj[d-1][k]|=1<<i;}}return t;};
 for(int s=0;s<N;s++){int c=0;for(int i=0;i<k;i++)c+=(s/p3[i]%3)>0;num[s]=c;by[c].push_back(s);}
 for(int c=0;c<=k;c++)for(int s:by[c]){for(int i=0;i<k;i++){int d=s/p3[i]%3;if(d&&art[s-d*p3[i]])own[s]=min(own[s],own[s-d*p3[i]]),art[s]=1;}
   if(own[s]==1||k+1<7)continue;R r(st(s));int t=r.tot(own[s]==INF);if(t)own[s]=t,art[s]=1;}
 vector<G> cls(N);
 for(int s:by[k]){G h=g;int n=0;for(int i=0;i<k;i++)if(s/p3[i]%3==2)n|=1<<i,h[i]|=1<<k;h.push_back(n);cls[s]=can(h);
   if(own[s]==INF&&k+1>=7&&!L.count(cls[s])){R r(st(s));r.nodes=0;int bu=k+1==10?3000:M;r.lim=4*bu;int z=r.solve(bu,mk[s]);if(z>0)own[s]=z,art[s]=2;}}
 while(true){
  vector<int>v(N,INF),mv(N,-1),zi(N,0);
  for(int c=0;c<=k;c++)for(int s:by[c]){for(int i=0;i<k&&!zi[s];i++){int d=s/p3[i]%3;if(d)zi[s]=zi[s-d*p3[i]];}
    if(zi[s]||own[s]==1||!sz.count(c+1))continue;
    int U=0;for(int i=0;i<k;i++)if(s/p3[i]%3)U|=1<<i;G u=sub(g,U);int n=0,q=0;for(int i=0;i<k;i++){int d=s/p3[i]%3;if(d){if(d==2){n|=1<<q;u[q]|=1<<c;}q++;}}u.push_back(n);if(L.count(can(u)))zi[s]=U|1<<k;}
  for(int c=k;c>=0;c--)for(int s:by[c]){v[s]=zi[s]?1:own[s];if(v[s]==1)continue;if(c==k){if(v[s]==INF)v[s]=KL;continue;}for(int i=0;i<k;i++)if(s/p3[i]%3==0){int z=v[s+p3[i]]+v[s+2*p3[i]];if(z<v[s])v[s]=z,mv[s]=i;}}
  set<pair<int,G>>need;long lv=0;Bits out;function<void(int)>go=[&](int s){if(mv[s]>=0){put(out,1,3);put(out,mv[s],4);go(s+p3[mv[s]]);go(s+2*p3[mv[s]]);return;}
    lv++;if(own[s]==1||(own[s]<INF&&!zi[s])){if(art[s]==1){R r(st(s));if(!r.tot(true,&out))exit(3);}else cat(out,mk[s]);return;}
    if(zi[s]){St t=st(s);int U=zi[s];int c=0;vector<int>p;G u;for(int i=0;i<=k;i++)if(U>>i&1)p.push_back(i);c=p.size();for(int i=0;i<c;i++){int n=0;for(int j=0;j<c;j++)if(t.adj[1][p[i]]>>p[j]&1)n|=1<<j;u.push_back(n);}zitat(can(u),t,U,out);return;}
    need.insert({B(cls[s],(1<<(k+1))-1),cls[s]});};go(0);
  if(need.empty()){L[g]=order.size();sz.insert(k);order.push_back({g,out});stat[k][0]++;stat[k][1]+=lv;stat[k][2]+=out.size();return;}
  refute(need.begin()->second);}
}
int main(int c,char**a){if(c>1)M=atoi(a[1]);if(c>2)KL=atoi(a[2]);if(c>3)ZK=atoi(a[3]);p3[0]=1;for(int i=1;i<11;i++)p3[i]=3*p3[i-1];
 for(int m=0;m<1024;m++){if(pc(m)==4)ix[m]=F4.size(),F4.push_back(m);if(pc(m)==6)ix[m]=F6.size(),F6.push_back(m);}
 refute(G(1,0));long bits=0;
 for(auto&e:order){const G&g=e.first;int k=g.size();unsigned long long b=0;int n=0;for(int j=1;j<k;j++)for(int i=0;i<j;i++,n++)if(g[j]>>i&1)b|=1ULL<<n;
  Bits x=e.second;x.push_back(1);bits+=x.size();while(x.size()%4)x.push_back(0);string h;for(int i=(int)x.size()-4;i>=0;i-=4)h+="0123456789abcdef"[x[i]|x[i+1]<<1|x[i+2]<<2|x[i+3]<<3];printf("%d %llu %s\n",k,b,h.c_str());}
 fprintf(stderr,"M %d KL %d Muster %zu KB %ld\n",M,KL,order.size(),bits/8000);for(auto&e:stat)fprintf(stderr,"%d: %ld Muster %ld Blaetter %ld KB\n",e.first,e.second[0],e.second[1],e.second[2]/8000);}
'''


def wrap(items,ind='  ',sep=', '):
    out=[];cur=ind
    for k,s in enumerate(items):
        t=s+(sep if k<len(items)-1 else '')
        if len(cur)+len(t.rstrip())>100: out.append(cur.rstrip());cur=ind
        cur+=t
    out.append(cur.rstrip());return '\n'.join(out)
def tab(l):  # l Liste von Paaren, exakter Baum ohne Fuellung
    n=len(l)
    def f(o,s): return [f'(.b {l[o][0]} {l[o][1]})'] if o+s>=n else ['(.k']+f(o,2*s)+f(o+s,2*s)[:-1]+[f(o+s,2*s)[-1]+')']
    w=f(0,1);w[0]=w[0][1:];w[-1]=w[-1][:-1]
    out=[];cur='   '
    for t in w:
        if len(cur)+len(t)+1>100: out.append(cur);cur='   '
        cur+=' '+t
    return '\n'.join(out+[cur]).strip()
def teil(T,k=None): return hex(sum(1<<m for m in range(1024) if m&T==m and (k is None or bin(m).count('1')==k)))
def kopf():
    pc=lambda m:bin(m).count('1')
    F=[m for m in range(1024) if pc(m)==4];S=[m for m in range(1024) if pc(m)==6]
    r={'ALLES':hex(2**1024-1),'OHNE':',\n'.join('  '+hex(sum(1<<m for m in range(1024) if not m>>i&1)) for i in range(10)),
     'ZWEIER':hex(sum(1<<m for m in range(1024) if pc(m)==2)),
     'VT':tab([(m,teil(m,2)) for m in F]),'ST':tab([(m,teil(m)) for m in S]),'NT':tab([(m,teil(m)) for m in [1023-(1<<i) for i in range(10)]]),
     'PL':wrap([f'({i}, {j})' for j in range(10) for i in range(j)])}
    t=KOPF
    for k,v in r.items(): t=t.replace(f'@{k}@',v)
    return t
def daten(z,von,bis,name):
    return f'def {name} : List Nat := [\n'+',\n'.join('  0x'+x[2] for x in z[von:bis])+']\n'
def suche():
    with TemporaryDirectory() as tmp:
        src = Path(tmp)/'baum.cpp'
        src.write_text(SUCHE)
        subprocess.run(['c++', '-O2', '-std=c++17', str(src), '-o', tmp+'/baum'], check=True)
        return subprocess.run([tmp+'/baum', *GRENZEN], check=True, capture_output=True, text=True).stdout

def preis(block):
    """Geschaetzte Kernelzeit in ms aus den Knotenarten der Baeume (Messung vom 25. Dezember)."""
    c = Counter()
    def lies(x):
        t = x & 7; y = x >> 3; c[t] += 1
        if t == 4:
            y >>= 4
            for _ in range(3):
                k = y & 7; y >>= 3 + 8*k; c[8] += k
            return y
        if t == 1: return lies(lies(y >> 4))
        if t in (2, 3): return lies(lies(y >> 8))
        return y >> (51 if t == 7 else 10)
    for h in re.findall(r'0x[0-9a-f]+', block): lies(int(h, 16))
    return 0.11*c[8] + 14.57*(c[5]+c[6]) + 1.83*c[7]
def teilen(text, ziel, N=3):
    sys.setrecursionlimit(10000)
    i = text.index('def daten0'); j = text.index('/-- All patterns are refuted. -/')
    kopf, mitte, ende = text[:i], text[i:j], text[j:]
    bl = re.findall(r'def daten\d+ : List Nat := \[\n.*?\]\n\nset_option maxRecDepth 100000 in\ntheorem gut\d+ : [^\n]*\n\n', mitte, re.S)
    assert ''.join(bl) == mitte, 'unerwarteter Aufbau'
    p = [preis(b) for b in bl]; teile = [[] for _ in range(N)]; last = [0.0]*N
    for k in sorted(range(len(bl)), key=lambda k: -p[k]):
        t = last.index(min(last)); teile[t].append(k); last[t] += p[k]
    namen = ['ZehnBaum'+chr(65+t) for t in range(N)]
    (ziel/'ZehnKopf.lean').write_text(kopf.rstrip('\n')+'\n\nend Kern.Zehner\n')
    for n, T in zip(namen, teile):
        (ziel/(n+'.lean')).write_text('import ZehnKopf\n\n/-! Teil der Suchbäume, ERZEUGT. -/\n\nnamespace Kern.Zehner\n\nset_option Elab.async false\n\n'
            + ''.join(bl[k] for k in sorted(T)) + 'end Kern.Zehner\n')
    (ziel/'ZehnBaum.lean').write_text(''.join(f'import {n}\n' for n in namen)+'\nnamespace Kern.Zehner\n\n'+ende)

if __name__=='__main__':
    ziel = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent
    z = [l.split() for l in suche().splitlines()]
    t = kopf()+'/-- Codes of all patterns. -/\ndef codes : Tab :=\n  '+tab([(int(x[1])*16+int(x[0]),0) for x in z])+'\n\n'
    grenzen = list(range(0,len(z),12))+[len(z)]
    m = len(grenzen)-1
    for i,(a,b) in enumerate(zip(grenzen,grenzen[1:])):
        t += daten(z,a,b,f'daten{i}')+f'\nset_option maxRecDepth 100000 in\ntheorem gut{i} : folge codes daten{i} {a} = true := by decide +kernel\n\n'
    t += '/-- All patterns are refuted. -/\ntheorem gesamt : kette codes [\n'+wrap([f'daten{i}' for i in range(m)])+'] 0 :=\n  \u27e8'+wrap([f'gut{i}' for i in range(m)]+['trivial']).strip()+'\u27e9\n\n'
    teilen(t+'end Kern.Zehner\n', ziel)
