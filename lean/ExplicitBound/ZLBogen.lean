/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLDaten6
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
namespace ZL
def bogen {d : ℕ} (E : Finset (Finset (Fin d))) (r : ℕ) : ℕ :=
  ∑ e ∈ E, ((E.erase e).filter fun f => (e ∪ f).card = r).card

def BogenRegel {d : ℕ} (E : Finset (Finset (Fin d))) (C : ℕ) : Prop :=
  128 + 3 * bogen E 3 ≤ 44 * E.card + 4 * bogen E 4 + 8 * C

instance {d : ℕ} (E : Finset (Finset (Fin d))) (C : ℕ) : Decidable (BogenRegel E C) := by
  unfold BogenRegel; infer_instance

namespace Acht.Mehr

def Bedarf (H : G) : Prop :=
  BogenRegel H 0 ∨ H = ∅ ∨ H = {{0,1}} ∨ H = {{0,3},{1,2}} ∨ H = {{0,1},{0,2}} ∨
    H = {{0,1},{0,2},{0,3}} ∨ H = {{0,1},{0,2},{1,2}}
instance (H : G) : Decidable (Bedarf H) := by unfold Bedarf; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem bedarf : ∀ H ∈ rep6, Bedarf H ∧ Bedarf (innen.powersetCard 2 \ H) := by
  decide +kernel

theorem formenwert :
    BogenRegel (∅ : G) 16 ∧ BogenRegel ({{0,1}} : G) 11 ∧ BogenRegel ({{0,3},{1,2}} : G) 4 ∧
    BogenRegel ({{0,1},{0,2}} : G) 6 ∧ BogenRegel ({{0,1},{0,2},{0,3}} : G) 2 ∧
    BogenRegel ({{0,1},{0,2},{1,2}} : G) 2 := by decide +kernel
end Acht.Mehr
end ZL
