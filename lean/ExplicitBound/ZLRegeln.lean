/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKlein

open Finset
namespace ZL.Acht
def stern (v : Fin 8) : G := innen.image (fun i => {v,i})
def rot (g : G) : G := (innen.powersetCard 2 \ g) ∪ stern 6
def blau (g : G) : G := g ∪ stern 7
def darin (E : G) (y : X) := E.filter (fun e => e ⊆ y)

def Bedingung (R B : G) (y : X) (A : G) (n : ℕ) : Prop :=
  y.card = 6 ∧ 6 ≤ (darin R y).card ∧
  (∀ x ∈ A, x ⊆ y ∧ x.card = 4 ∧ x.powersetCard 2 ⊆ R) ∧
  n + 5 ≤ (darin B y).card + A.card

instance bedingungEntsch (R B : G) (y : X) (A : G) (n : ℕ) :
    Decidable (Bedingung R B y A n) := by unfold Bedingung; infer_instance

def Regel (g : G) (y : X) (A : G) (n : ℕ) : Prop :=
  Bedingung (rot g) (blau g) y A n ∨ Bedingung (blau g) (rot g) y A n
instance regelEntsch (g : G) (y : X) (A : G) (n : ℕ) : Decidable (Regel g y A n) := by
  unfold Regel; infer_instance

def direkt (g U : G) : Prop :=
  13 ≤ U.card ∧ ∀ y ∈ U, Bedingung (rot g) (blau g) y ∅ 1
instance direktEntsch (g U : G) : Decidable (direkt g U) := by unfold direkt; infer_instance
end ZL.Acht
