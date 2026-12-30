/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNDeckung
import TenColors.DrittEnde

/-! R₈(D₅) = R₈(D₆) = 32, without the hypothesis `Lokal17`. -/
open Finset
namespace Kern.ZN

theorem acht22_eins : Aus 8 22 4 4 1 := by
  intro k c P L H st p8 l4 h4 s1
  have h : Eins8 c P L H := ⟨st,p8,l4,h4,s1⟩
  obtain ⟨t,hT⟩ := card_eq_one.mp s1
  have one : (P \ (L ∪ H)).card = 1 := by
    rw [card_sdiff_of_subset (union_subset st.teilL st.teilH)]
    have := card_union_add_card_inter L H
    omega
  obtain ⟨f,hF⟩ := card_eq_one.mp one
  let tag := fun p : Equiv.Perm (Fin 22) => decide (cut p 19 ∈ treffer c f)
  let D := fun s => (univ : Orders 22).filter fun p => tag p = s
  have full : ∀ p ∈ (univ : Orders 22), tag p ∈ (univ : Finset Bool) := fun _ _ => mem_univ _
  have bill : 3301276 * (univ : Orders 22).card ≤
      pay univ (group c (H \ L)) w1 20 + pay univ (treffer c t) w1 20 := by
    rw [card_eq_sum_card_fiberwise full, mul_sum, pay_split tag full,
      pay_split (M := treffer c t) tag full, ← sum_add_distrib]
    refine sum_le_sum fun s _ => need h hT hF (G := D s) ?_ s ?_
    · intro p hp q eq
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change decide (cut q 19 ∈ treffer c f) = s
      rw [← eq 19 (.inr le_rfl)]
      exact (mem_filter.mp hp).2
    · intro p hp
      rw [← (mem_filter.mp hp).2]
      exact decide_eq_true_iff.symm
  have u := upper h hT
  have b := shared h hT
  have pos : 0 < (univ : Orders 22).card := card_pos.mpr univ_nonempty
  omega

theorem acht : IsLeast (dimensionen 8 5) 32 ∧ IsLeast (dimensionen 8 6) 32 :=
  acht_aus_eins acht22_eins

theorem bis_acht (k : ℕ) (le : k ≤ 8) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  rcases (by omega : k ≤ 7 ∨ k = 8) with a | rfl
  · exact bis_sieben k a
  · exact acht
end Kern.ZN
