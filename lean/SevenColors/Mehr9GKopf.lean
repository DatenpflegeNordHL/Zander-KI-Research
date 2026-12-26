/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehr9Kopf
/-! Checker for the final step on nine points with a fixed graph `G` of colour 2. (generated)
  Soundness is proved in Mehr9Graph.lean.

A state consists of `pa`, `pb`, sets of six-sets with at least six pairs of colour 0 and 1, and `a`,
`b`, sets of pairs of colour 0 and 1.  Marks (3 bits):
1 branches on the colour of a pair, 5 on the kind of a seven-set with at most two pairs in `G`,
2 is a leaf by counting, 3 names balanced six-sets, 4 a six-set of `pa` with ten pairs outside
colour 0, 6 says that all of a goal `feld E j` is in `pa` or in `pb`, 7 refers to a state of the table `Z`. -/

namespace Kern.Neuner
set_option maxRecDepth 100000
noncomputable section
open Zehner (mit bit mind hol Tab)

local notation "wenn[" β "] " b:max t:max f:max => @Bool.rec (fun _ => β) f t b
local notation "falls " b:max t:max " sonst " f => @Bool.rec (fun _ => Nat) f t b

/-- The pairs outside the pair `w`, 36 bits each. -/
def siebenN : Nat := 0x1fffff007e07fff00bef83ff00df7bc3f00efbddc700f7deed900fbef76a00fdf7bb43f0007fff5f00f83ff6f017bc3f7701bddc77b01deed97d01ef76a7e01f7bb49f3e003ffaf5e03c3fb76e05dc7bb7606ed9bd7a0776abe7c07bb4cf9e7803fd7aeb81c7dbb6d82d9ddbae836adebcf03b4e7cf39c07ebd75ac19eddb6b42aeedd73834f3e79ccc1f5ebad542f6edb5984f9f3ce648faf5d6a90fcf9e7320
/-- The six-sets outside the pair `w`, 84 bits each. -/
def teileN : Nat := 0x7f000000000000000001f8100000000000000003e0820000000000000003c2104000000000000001c4420800000000000000648841000000000000000a91082000000000000000d2210400000000000003f0000001000000000007c10000002000000000078420000004000000000388840000008000000000c91080000010000000001522100000020000000001a4420000004000000003e0000100000800000003c2000020000100000001c4400004000020000000648800008000040000000a91000010000080000000d2200002000010000000f0002000400002000000710004000800004000001920008001000008000002a4001000200001000000348002000400002000001c0100400080000400000640200800100000800000a80401000200001000000d0080200040000200000304100400080000400000508200800100000800000610401000200001000000920802000400002000000a41004000800004000000c82008001000008000000
def siebenE (w : Nat) : Nat := Nat.mod (Nat.div siebenN (Nat.pow 2 (Nat.mul 36 w))) 0x1000000000
def teile (w : Nat) : Nat := Nat.mod (Nat.div teileN (Nat.pow 2 (Nat.mul 84 w))) 0x1000000000000000000000

/-- Six-sets inside a seven-set with at most two pairs in `G`. -/
def grund (G : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) 0 (fun w r => wenn[Nat] (mind 3 (Nat.land G (siebenE w))) r (Nat.lor r (teile w))) 36

/-- `k` further balanced six-sets with numbers from `v` on, `u` is the union so far. -/
def balanceG (pa pb a b : Nat) (f : Nat → Bool) (k : Nat) : Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Bool)
    (fun _ _ u => f u) (fun _ r y v u =>
    mit (Nat.mod y 128) fun t => wenn[Bool] (Nat.ble v t) (wenn[Bool] (Nat.blt t 84)
      (mit (sechs t) fun U => wenn[Bool] (wenn[Bool] (bit pa t) true (mind 6 (Nat.land a U)))
        (wenn[Bool] (wenn[Bool] (bit pb t) true (mind 6 (Nat.land b U)))
        (mit (Nat.div y 128) fun y => mit (Nat.lor u U) fun u => r y (Nat.succ t) u) false) false)
      false) false) k

def zaehlG (G my a b i : Nat) : Bool :=
  wenn[Bool] (Nat.beq i 0) (mind 24 (Nat.lor G b))
    (wenn[Bool] (Nat.beq i 1) (mind 24 (Nat.lor G a)) (mind 6 (Nat.land a my)))

/-- Goal number `j`, 96 bits each. -/
def feld (E j : Nat) : Nat := Nat.mod (Nat.div E (Nat.pow 2 (Nat.mul 96 j))) (Nat.pow 2 96)

def schrittG (Z : Tab) (cz G E my : Nat) (r : Nat → Nat → Nat → Nat → Nat → Nat) (x pa pb a b : Nat) : Nat :=
  mit (Nat.mod x 8) fun t => mit (Nat.div x 8) fun y =>
  falls (Nat.beq t 3)
    (mit (Nat.mod y 8) fun k => mit (Nat.div y 8) fun z =>
      wenn[Nat] (balanceG pa pb a b (fun u => mind (Nat.sub 6 k) (Nat.xor G (Nat.land G u))) k z 0 0) (Nat.div z (Nat.pow 128 k)) 0) sonst
  falls (Nat.beq t 2)
    (wenn[Nat] (zaehlG G my a b (Nat.mod y 4)) (Nat.div y 4) 0) sonst
  falls (Nat.beq t 1)
    (mit (Nat.mod y 64) fun e => wenn[Nat] (Nat.blt e 36) (wenn[Nat] (bit G e) 0
      (mit (Nat.div y 64) fun z => mit (Nat.pow 2 e) fun p =>
        mit (Nat.lor a p) fun a' => mit (r z pa pb a' b) fun z =>
        mit (Nat.lor b p) fun b' => r z pa pb a b')) 0) sonst
  falls (Nat.beq t 4)
    (mit (Nat.mod y 128) fun t => wenn[Nat] (bit pa t)
      (wenn[Nat] (mind 10 (Nat.land (Nat.lor G b) (sechs t))) (Nat.div y 128) 0) 0) sonst
  falls (Nat.beq t 5)
    (mit (Nat.mod y 64) fun w => wenn[Nat] (Nat.blt w 36)
      (wenn[Nat] (mind 3 (Nat.land G (siebenE w))) 0
        (mit (Nat.div y 64) fun z => mit (teile w) fun q =>
          mit (Nat.lor pa q) fun pa' => mit (r z pa' pb a b) fun z =>
          mit (Nat.lor pb q) fun pb' => r z pa pb' a b)) 0) sonst
  falls (Nat.beq t 6)
    (mit (feld E (Nat.mod y 16)) fun F => wenn[Nat] (Nat.beq (Nat.land F pa) F) (Nat.div y 16)
      (wenn[Nat] (Nat.beq (Nat.land F pb) F) (Nat.div y 16) 0)) sonst
  falls (Nat.beq t 7)
    (wenn[Nat] (Nat.blt (Nat.mod y 4096) cz) (hol Z (Nat.mod y 4096) fun ma mb =>
      wenn[Nat] (Nat.beq (Nat.land ma a) ma) (wenn[Nat] (Nat.beq (Nat.land mb b) mb)
        (Nat.div y 4096) 0) 0) 0) sonst 0

/-- Reads one tree of depth at most `d`.  Zero means failure, else the remaining data. -/
def laufG (Z : Tab) (cz G E my d : Nat) : Nat → Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ _ => 0)
    (fun _ r => schrittG Z cz G E my r) d

/-- No table. -/
def leer : Tab := .b 0 0
/-- No goal: there is no six-set with number 84. -/
def nichts : Nat := 0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000

/-- One of the goals in `E` holds for colour 0 or for colour 1. -/
def einig (G E x : Nat) : Bool := Nat.blt 0 (laufG leer 0 G E 0 60 x 0 0 0 0)

/-- The data refute the states of `Z` from `i` on, if the six-set `t` has at most five pairs of
colour 0. -/
def stueck (Z : Tab) (G p t : Nat) (l : List Nat) : Nat → Bool :=
  @List.rec _ (fun _ => Nat → Bool) (fun _ => true) (fun x _ r i => wenn[Bool]
    (hol Z i fun ma mb => Nat.blt 0 (laufG leer 0 G nichts (sechs t) 60 x p 0 ma mb))
    (mit (Nat.succ i) r) false) l

/-- The tree above the states of `Z`. -/
def oben (Z : Tab) (cz G p t x : Nat) : Bool :=
  Nat.blt 0 (laufG Z cz G nichts (sechs t) 60 x p 0 0 0)

end
end Kern.Neuner
