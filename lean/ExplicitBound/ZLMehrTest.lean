/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRegeln
import ExplicitBound.ZLTeile

open Finset
namespace ZL.Acht.Mehr

def passt (Q E : G) (r : List G) (g : G) (z : Zug) : Bool :=
  z.ok E r g && decide (∀ e ∈ Q, e.image z.p ∈ Q)

def R (E g : G) := E \ g ∪ stern 6
def B (g : G) := g ∪ stern 7

def Direkt (E : G) (C : ℕ) (g U : G) : Prop :=
  10+C ≤ 2*U.card ∧ ∀ y ∈ U, Bedingung (R E g) (B g) y ∅ 1
instance (E : G) (C : ℕ) (g U : G) : Decidable (Direkt E C g U) := by
  unfold Direkt; infer_instance

def zeug (E : G) (C : ℕ) (l : List G) (g U : G) : Bool :=
  if U = ∅ then decide (g ∈ l) else decide (Direkt E C g U)

end ZL.Acht.Mehr
