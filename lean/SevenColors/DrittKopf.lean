/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittTafel

/-! # The checker for eleven points

The points are a nine-set `0..8` without `C`-pairs and two further points `9, 10` whose pair has
colour `C`.  A state are four numbers: bit `m` of `ha`, `hb`, `hc` says that the set `m` has colour
`A` (pairs only), `B`, `C` (pairs, and four-sets with six `A`-pairs), bit `m` of `hn` says that the
pair `m` does not have colour `C`.  The colours `A, B, C` are 0, 1, 2.

A pattern is a state, given by a list of sets.  The patterns are refuted one after the other; the
last one is the empty pattern.  The data are bit streams, lowest bit first.  Mark (3 bits):
1 colour of a pair with `hn`: `A`, `B`,
2 colour of a pair: `C`, `A`, `B`,
3 a pair is `C` or not,
4 colour of a four-set with six `A`-pairs: `B`, `C`,
5 a nine-set in which both minority colours are blocked, with the forced six-sets,
6 a five-set, a six-set, a point without `C`-pair, the exception,
7 an earlier pattern with the renaming of the points.
Soundness is proved in DrittRegel.lean. -/

namespace Kern.Elfer
open Zehner (Tab mit bit hol mind mono)

local notation "wenn[" β "] " b:max t:max f:max => @Bool.rec (fun _ => β) f t b
local notation "falls " b:max t:max " sonst " f => @Bool.rec (fun _ => Nat) f t b

/-- `c` further six-sets below `W` in which two colours are blocked, then six hits. -/
noncomputable def gruppe (hs ht W c : Nat) : Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Bool) (fun _ x => mind 6 x) (fun _ r y x =>
    hol sechserT (Nat.mod y 512) fun T U =>
      wenn[Bool] (bit W T) (wenn[Bool] (mind 6 (Nat.land hs U)) (wenn[Bool] (mind 6 (Nat.land ht U))
        (mit (Nat.div y 512) fun y => mit (Nat.lor (Nat.xor x (Nat.land x U)) (Nat.pow 2 T)) fun x =>
          r y x) false) false) false) c

/-- Six `s`-hits and six `r`-hits below `W`, the latter with forced six-sets. -/
noncomputable def blatt (W ha hs hr c y : Nat) : Bool :=
  wenn[Bool] (mind 6 (Nat.land hs W)) (gruppe ha hs W c y (Nat.land hr W)) false

def paar (i j : Nat) : Nat := Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)

def stelle (q i : Nat) : Nat := Nat.mod (Nat.div q (Nat.pow 16 i)) 16

/-- Exception: `s` is the only `C`-neighbour of `u`, all pairs of `l` but `l s` are `A`, `l s` and
`k s` are `B`, and the only `C`-neighbour of `w` is not `s` (witness `z`). -/
noncomputable def ausnahme (u w s z l k ha hb hc hn : Nat) : Bool :=
  wenn[Bool] (Nat.blt s 9) (wenn[Bool] (Nat.blt z 9) (wenn[Bool] (Nat.blt l 9)
  (wenn[Bool] (Nat.blt k 9) (wenn[Bool] (Nat.beq k l) false
  (wenn[Bool] (bit hc (paar s u)) (wenn[Bool] (bit hb (paar l s)) (wenn[Bool] (bit hb (paar k s))
  (hol sternT u fun _ U => wenn[Bool] (mono (Nat.lor hn (Nat.pow 2 (paar s u))) U)
  (hol sternT l fun _ L => wenn[Bool] (mono (Nat.lor ha (Nat.pow 2 (paar l s))) L)
  (wenn[Bool] (Nat.beq z s) (bit hn (paar s w)) (bit hc (paar z w))) false) false)
  false) false) false)) false) false) false) false

/-- The small leaves. -/
noncomputable def klein (y ha hb hc hn : Nat) : Nat :=
  mit (Nat.mod y 4) fun t => mit (Nat.mod (Nat.div y 4) 2) fun f => mit (Nat.div y 8) fun z =>
  falls (Nat.beq t 0) (hol fuenferT (Nat.mod z 512) fun _ P =>
    wenn[Nat] (mind 6 (Nat.land (wenn[Nat] (Nat.beq f 0) hb hc) P)) (Nat.div z 512) 0) sonst
  falls (Nat.beq t 1) (hol sechserT (Nat.mod z 512) fun _ U => mit (Nat.land U zweier) fun P =>
    wenn[Nat] (mind 6 (Nat.land (wenn[Nat] (Nat.beq f 0) hb hc) P))
      (wenn[Nat] (mind 4 (Nat.land (wenn[Nat] (Nat.beq f 0) hc hb) P)) (Nat.div z 512) 0) 0) sonst
  falls (Nat.beq t 2) (hol sternT (Nat.add 9 f) fun _ U => wenn[Nat] (mono hn U) z 0) sonst
    (wenn[Nat] (ausnahme (Nat.add 9 f) (Nat.sub 10 f) (Nat.mod z 16) (Nat.mod (Nat.div z 16) 16)
      (Nat.mod (Nat.div z 256) 16) (Nat.mod (Nat.div z 4096) 16) ha hb hc hn) (Nat.div z 65536) 0)

/-! ### Patterns -/

/-- The next pair `m` of the list, renamed by `q`. -/
def zwei (q x : Nat) : Nat := paar (stelle q (Nat.mod x 11)) (stelle q (Nat.mod (Nat.div x 11) 11))

/-- The next four-set `m` of the list. -/
def vier (q x : Nat) : Nat := Nat.lor (zwei q x) (zwei q (Nat.div x 121))

/-- The next `c` sets, added to `h`. -/
noncomputable def sammle (F : Nat → Nat) (w c : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat) (fun _ h => h)
    (fun _ r x h => mit (Nat.lor h (Nat.pow 2 (F x))) fun h => mit (Nat.div x w) fun x => r x h) c

/-- The state of the pattern `c`, renamed by `q`, over the given state. -/
noncomputable def lies {β : Type} (q c ha hb hc hn : Nat) (k : Nat → Nat → Nat → Nat → β) : β :=
  mit (Nat.mod c 64) fun na => mit (Nat.mod (Nat.div c 64) 64) fun nb =>
  mit (Nat.mod (Nat.div c 4096) 64) fun nc => mit (Nat.mod (Nat.div c 262144) 64) fun nn =>
  mit (Nat.mod (Nat.div c 16777216) 64) fun mb => mit (Nat.mod (Nat.div c 1073741824) 64) fun mc =>
  mit (Nat.div c 68719476736) fun x =>
  mit (sammle (zwei q) 121 na x ha) fun ha => mit (Nat.div x (Nat.pow 121 na)) fun x =>
  mit (sammle (zwei q) 121 nb x hb) fun hb => mit (Nat.div x (Nat.pow 121 nb)) fun x =>
  mit (sammle (zwei q) 121 nc x hc) fun hc => mit (Nat.div x (Nat.pow 121 nc)) fun x =>
  mit (sammle (zwei q) 121 nn x hn) fun hn => mit (Nat.div x (Nat.pow 121 nn)) fun x =>
  mit (sammle (vier q) 14641 mb x hb) fun hb => mit (Nat.div x (Nat.pow 14641 mb)) fun x =>
  mit (sammle (vier q) 14641 mc x hc) fun hc => k ha hb hc hn

/-- `q` lists all numbers below eleven, those below nine first. -/
def umb (q : Nat) : Bool :=
  Nat.beq (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.pow 2 (stelle q 0)) (Nat.pow 2 (stelle q 1)))
    (Nat.lor (Nat.pow 2 (stelle q 2)) (Nat.pow 2 (stelle q 3))))
    (Nat.lor (Nat.lor (Nat.pow 2 (stelle q 4)) (Nat.pow 2 (stelle q 5)))
    (Nat.lor (Nat.pow 2 (stelle q 6)) (Nat.pow 2 (stelle q 7))))) (Nat.pow 2 (stelle q 8))) 511 &&
  Nat.beq (Nat.lor (Nat.pow 2 (stelle q 9)) (Nat.pow 2 (stelle q 10))) 1536

/-- Pattern `j`, renamed by `q`, is part of the state: adding it changes nothing. -/
noncomputable def zitat (C : Tab) (n j q ha hb hc hn : Nat) : Bool :=
  wenn[Bool] (Nat.blt j n) (wenn[Bool] (umb q) (hol C j fun c _ =>
    lies q c ha hb hc hn fun a b c n => wenn[Bool] (Nat.beq a ha) (wenn[Bool] (Nat.beq b hb)
      (wenn[Bool] (Nat.beq c hc) (Nat.beq n hn) false) false) false) false) false

/-- One step of `lauf`. -/
noncomputable def schritt (C : Tab) (n : Nat) (r : Nat → Nat → Nat → Nat → Nat → Nat)
    (x ha hb hc hn : Nat) : Nat :=
  mit (Nat.mod x 8) fun t => mit (Nat.div x 8) fun y =>
  falls (Nat.beq t 5)
    (hol neunerT (Nat.mod (Nat.div y 2) 64) fun _ W => mit (Nat.mod (Nat.div y 128) 8) fun c =>
      mit (Nat.div y 1024) fun z => wenn[Nat] (wenn[Bool] (Nat.beq (Nat.mod y 2) 0)
        (blatt W ha hb hc c z) (blatt W ha hc hb c z)) (Nat.div z (Nat.pow 512 c)) 0) sonst
  falls (Nat.beq t 1)
    (hol paarT (Nat.mod y 64) fun m b => wenn[Nat] (bit hn m)
      (mit (Nat.div y 64) fun z => mit (Nat.lor ha b) fun ka => mit (Nat.lor hb b) fun kb =>
        mit (r z ka hb hc hn) fun z => r z ha kb hc hn) 0) sonst
  falls (Nat.beq t 4)
    (hol viererT (Nat.mod y 512) fun m P => wenn[Nat] (mono ha P)
      (mit (Nat.div y 512) fun z => mit (Nat.lor hb (Nat.pow 2 m)) fun kb =>
        mit (Nat.lor hc (Nat.pow 2 m)) fun kc => mit (r z ha kb hc hn) fun z => r z ha hb kc hn)
      0) sonst
  falls (Nat.beq t 2)
    (hol paarT (Nat.mod y 64) fun _ b => mit (Nat.div y 64) fun z => mit (Nat.lor hn b) fun kn =>
      mit (Nat.lor hc b) fun kc => mit (Nat.lor ha b) fun ka => mit (Nat.lor hb b) fun kb =>
        mit (r z ha hb kc hn) fun z => mit (r z ka hb hc kn) fun z => r z ha kb hc kn) sonst
  falls (Nat.beq t 3)
    (hol paarT (Nat.mod y 64) fun _ b => mit (Nat.div y 64) fun z => mit (Nat.lor hn b) fun kn =>
      mit (Nat.lor hc b) fun kc => mit (r z ha hb kc hn) fun z => r z ha hb hc kn) sonst
  falls (Nat.beq t 7)
    (mit (Nat.mod y 32768) fun j => mit (Nat.div y 32768) fun z =>
      mit (Nat.mod z (Nat.pow 16 11)) fun q =>
      wenn[Nat] (zitat C n j q ha hb hc hn) (Nat.div z (Nat.pow 16 11)) 0) sonst
  falls (Nat.beq t 6) (klein y ha hb hc hn) sonst 0

/-- Reads one tree of depth at most `d`, using the patterns before `n`.  Zero means failure, else
the remaining data. -/
noncomputable def lauf (C : Tab) (n d : Nat) : Nat → Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ _ => 0)
    (fun _ r => schritt C n r) d

/-- The pairs below nine. -/
def innen : Nat := zweier &&& (2^512 - 1)

/-- The pair `9 10`. -/
def aussen : Nat := 2^1536

/-- The names in order. -/
def eigen : Nat := 0xa9876543210

/-- The data `x` refute pattern `n`. -/
noncomputable def ok (C : Tab) (n x : Nat) : Bool :=
  hol C n fun c _ => lies eigen c 0 0 aussen innen fun ha hb hc hn =>
    Nat.blt 0 (lauf C n 100 x ha hb hc hn)

/-- The data in the list refute the patterns from `n` on. -/
noncomputable def folge (C : Tab) (l : List Nat) : Nat → Bool :=
  @List.rec _ (fun _ => Nat → Bool) (fun _ => true)
    (fun x _ r n => wenn[Bool] (ok C n x) (mit (Nat.succ n) r) false) l

/-- The lists refute the patterns from `n` on, one list after the other. -/
def kette (C : Tab) : List (List Nat) → Nat → Prop
  | [], _ => True
  | l :: r, n => folge C l n = true ∧ kette C r (n + l.length)

end Kern.Elfer
