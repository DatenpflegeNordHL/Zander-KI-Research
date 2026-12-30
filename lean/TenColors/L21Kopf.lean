/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Bits

namespace Kern.ZN.L21.Test
open Neuner
open Zehner (mit bit mind pop)
noncomputable section
set_option maxRecDepth 100000

local notation "wenn[" β "] " b:max t:max f:max => @Bool.rec (fun _ => β) f t b
local notation "falls " b:max t:max " sonst " f => @Bool.rec (fun _ => Nat) f t b

def ganz : Nat := 0xfffffffff

def belegt (m a c t : Nat) : Bool :=
  mit (sechs t) fun u => mit (Nat.land u m) fun b =>
  wenn[Bool] (mind 6 b)
    (wenn[Bool] (mind 6 (Nat.land a u)) true
      (wenn[Bool] (mind 7 b)
        (wenn[Bool] (mind (Nat.add 5 (pop 5 (Nat.xor c (Nat.land c u)))) b) false true)
        (wenn[Bool] (mind 1 (Nat.land c (kreuz t))) true (mind 2 (Nat.xor c (Nat.land c u))))))
    false

def reihe (m a c k : Nat) : Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Bool) (fun _ _ => true) (fun _ r y v =>
    mit (Nat.mod y 128) fun t =>
    wenn[Bool] (Nat.ble v t)
      (wenn[Bool] (Nat.blt t 84)
        (wenn[Bool] (belegt m a c t) (mit (Nat.div y 128) fun z => r z (Nat.succ t)) false)
        false) false) k

def siebenC (m c t : Nat) : Bool :=
  wenn[Bool] (Nat.blt t 36)
    (mit (siebenE t) fun u => wenn[Bool] (mind 6 (Nat.land m u)) (mind 5 (Nat.land c u)) false)
    false

def cSchritt (k m : Nat) (r : Nat → Nat → Nat → Nat) (x a c : Nat) : Nat :=
  mit (Nat.mod x 8) fun t => mit (Nat.div x 8) fun y =>
  falls (Nat.beq t 2)
    (falls (reihe m a c 6 y 0) (Nat.div y 0x40000000000) sonst 0) sonst
  falls (Nat.beq t 1)
    (mit (Nat.mod y 64) fun e => falls (Nat.blt e 36)
      (falls (bit m e) 0 sonst
        mit (Nat.div y 64) fun z => mit (Nat.pow 2 e) fun p =>
        mit (Nat.lor c p) fun c' => mit (r z a c') fun z' =>
        mit (Nat.lor a p) fun a' => r z' a' c)
      sonst 0) sonst
  falls (Nat.beq t 3)
    (falls (Nat.beq k 11) (falls (mind 21 a) y sonst 0) sonst 0) sonst
  falls (Nat.beq t 4)
    (falls (siebenC m c (Nat.mod y 64)) (Nat.div y 64) sonst 0) sonst 0

def cLauf (k m d : Nat) : Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0) (fun _ r => cSchritt k m r) d

def weniger (n : Nat) : Nat := Nat.xor ganz (Nat.land ganz n)

def besser (k m n p q : Nat) : Bool :=
  wenn[Bool] (umb q)
    (wenn[Bool] (passt q p 0 m ganz ganz 36)
      (wenn[Bool] (Nat.blt (weniger n) p) true
        (wenn[Bool] (mind k m) (Nat.blt m p) false))
      false) false

def fuenfB (k m n t : Nat) : Bool :=
  wenn[Bool] (Nat.beq k 11) (wenn[Bool] (Nat.blt t 126)
    (mit (fuenf t) fun u => wenn[Bool] (mind 6 (Nat.land m u))
      (wenn[Bool] (mind 8 (Nat.land (wenn[Nat] (mind k m) m (weniger n)) u)) false true) false) false) false

def bSchritt (k : Nat) (r : Nat → Nat → Nat → Nat) (x m n : Nat) : Nat :=
  mit (Nat.mod x 8) fun t => mit (Nat.div x 8) fun y =>
  falls (Nat.beq t 1)
    (mit (Nat.mod y 64) fun e => falls (Nat.blt e 36)
      (mit (Nat.div y 64) fun z => mit (Nat.pow 2 e) fun p =>
        mit (Nat.lor m p) fun m' => mit (r z m' n) fun z' =>
        mit (Nat.lor n p) fun n' => r z' m n')
      sonst 0) sonst
  falls (Nat.beq t 2) (falls (mind k (weniger n)) 0 sonst y) sonst
  falls (Nat.beq t 3)
    (mit (Nat.mod y 0x1000000000) fun p => mit (Nat.div y 0x1000000000) fun z =>
      mit (Nat.mod z 0x1000000000) fun q =>
      falls (besser k m n p q) (Nat.div z 0x1000000000) sonst 0) sonst
  falls (Nat.beq t 4) (falls (mind k m) (cLauf k m 30 y 0 0) sonst 0) sonst
  falls (Nat.beq t 5)
    (mit (Nat.mod y 64) fun e => falls (Nat.blt e 36)
      (falls (mind 12 (Nat.land m (siebenE e))) (Nat.div y 64) sonst 0) sonst 0) sonst
  falls (Nat.beq t 6)
    (falls (fuenfB k m n (Nat.mod y 128)) (Nat.div y 128) sonst 0) sonst 0

def bLauf (k d : Nat) : Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0) (fun _ r => bSchritt k r) d

def bTest (k m n x : Nat) : Bool := Nat.blt 0 (bLauf k 40 x m n)
def cTest (k m a c x : Nat) : Bool := Nat.blt 0 (cLauf k m 30 x a c)
