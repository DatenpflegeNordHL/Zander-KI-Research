/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
namespace ZL
variable {α : Type*} [DecidableEq α] {W T : Finset α} {i r : ℕ}

theorem einschluss (sub : T ⊆ W) (ir : T.card ≤ r) (rw' : r ≤ W.card) :
    (𝔼 X ∈ W.powersetCard r, if T ⊆ X then (1:ℚ) else 0) =
    (r.choose T.card : ℚ) / W.card.choose T.card := by
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    card_filter_powersetCard_subset _ _ _ sub ir, card_powersetCard]
  have h := Nat.choose_mul (n := W.card) ir
  have p := Nat.choose_pos rw'
  have q := Nat.choose_pos (ir.trans rw')
  rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, mul_comm (↑(r.choose T.card) : ℚ)]
  exact_mod_cast h.symm

theorem einschluss_le (it : i ≤ T.card) (ir : i ≤ r) (rw' : r ≤ W.card) :
    (𝔼 X ∈ W.powersetCard r, if T ⊆ X then (1:ℚ) else 0) ≤
    (r.choose i : ℚ) / W.card.choose i := by
  by_cases sub : T ⊆ W
  · obtain ⟨U, ut, eq⟩ := exists_subset_card_eq it
    have h := einschluss (ut.trans sub) (by omega : U.card ≤ r) rw'
    rw [eq] at h
    rw [← h]
    refine expect_le_expect fun X _ => ?_
    split_ifs with a b <;> norm_num
    exact b (ut.trans a)
  · have eq : ∀ X ∈ W.powersetCard r, (if T ⊆ X then (1:ℚ) else 0) = 0 := by
      intro X hx
      exact ite_eq_right fun tx => sub (tx.trans (mem_powersetCard.mp hx).1)
    rw [expect_eq_zero eq]
    positivity

theorem mittel_summe (ir : i ≤ r) (rw' : r ≤ W.card) (f : Finset α → ℚ) :
    (𝔼 X ∈ W.powersetCard r, ∑ T ∈ X.powersetCard i, f T) =
      (r.choose i : ℚ) * 𝔼 T ∈ W.powersetCard i, f T := by
  have rewrite (X : Finset α) (hx : X ∈ W.powersetCard r) :
      ∑ T ∈ X.powersetCard i, f T =
      ∑ T ∈ W.powersetCard i, (if T ⊆ X then (1:ℚ) else 0) * f T := by
    have eq : X.powersetCard i = (W.powersetCard i).filter (· ⊆ X) := by
      ext T
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hx).1, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩
    rw [eq, sum_filter]
    simp
  rw [expect_congr rfl rewrite, expect_sum_comm]
  conv_rhs => rw [expect_eq_sum_div_card, card_powersetCard, ← mul_div_assoc, ← div_mul_eq_mul_div,
    mul_sum]
  apply sum_congr rfl
  intro T ht
  obtain ⟨sub, card⟩ := mem_powersetCard.mp ht
  rw [← expect_mul, einschluss sub (by omega) rw', card]

theorem mittel_mittel (ir : i ≤ r) (rw' : r ≤ W.card) (f : Finset α → ℚ) :
    (𝔼 X ∈ W.powersetCard r, 𝔼 T ∈ X.powersetCard i, f T) =
      𝔼 T ∈ W.powersetCard i, f T := by
  have h : (0:ℚ) < r.choose i := by exact_mod_cast Nat.choose_pos ir
  apply mul_left_cancel₀ h.ne'
  rw [← mittel_summe ir rw', mul_expect]
  apply expect_congr rfl
  intro X hx
  have size := (mem_powersetCard.mp hx).2
  rw [← card_mul_expect, card_powersetCard, size]

end ZL
