/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Dedup

open Finset
namespace ZL.Acht
abbrev X := Finset (Fin 8)
abbrev G := Finset X
def innen : X := {0,1,2,3,4,5}
def rand : X := {6,7}

def auswahl : List X → List G
  | [] => [∅]
  | e::l => auswahl l ++ (auswahl l).map (insert e)

def erweitert (l : List G) (neu : List X) : List G :=
  l.flatMap fun g => (auswahl neu).map (fun h => g ∪ h)

def synchron {α β} (ok : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::xs, b::ys => ok a b && synchron ok xs ys
  | _, _ => false

structure Zug where
  ziel : ℕ
  code : ℕ
  tausch : Bool

def Zug.p (z : Zug) (i : Fin 8) : Fin 8 :=
  ⟨z.code / (8^i.val) % 8, Nat.mod_lt _ (by decide)⟩

def Zug.ok (E : G) (r : List G) (g : G) (z : Zug) : Bool :=
  match r[z.ziel]? with
  | none => false
  | some h => decide (innen.image z.p = innen ∧
      z.p 6 = (if z.tausch then 7 else 6) ∧ z.p 7 = (if z.tausch then 6 else 7) ∧
      h ⊆ E ∧ ∀ e ∈ E, e.image z.p ∈ E ∧
        (e ∈ h ↔ (if z.tausch then e.image z.p ∉ g else e.image z.p ∈ g)))

end ZL.Acht
