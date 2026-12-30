/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLZeilen
import Mathlib.Algebra.BigOperators.Intervals

open Finset
open scoped BigOperators
namespace ZL
variable {α : Type*} [DecidableEq α] {W T : Finset α} {i n : ℕ}

def gang (W : Finset α) (f : Finset α → ℚ) : ℚ :=
  ∑ i ∈ range (W.card + 1), 𝔼 T ∈ W.powersetCard i, f T

theorem gang_letzter (f : Finset α → ℚ) (M : ℚ) (pos : 0 ≤ M)
    (last : ∀ X ⊆ W, f X ≠ 0 → gang X f ≤ M) : gang W f ≤ M := by
  induction e : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hit : f W ≠ 0
    · exact last W (Subset.refl _) hit
    replace hit := not_ne_iff.mp hit
    rcases n with _|n
    · rw [gang, e, sum_range_succ, sum_range_zero, zero_add, ← e, powersetCard_self,
        expect_singleton, hit]
      exact pos
    have le : n ≤ W.card := by omega
    have mid : gang W f = 𝔼 X ∈ W.powersetCard n, gang X f := by
      unfold gang
      rw [sum_range_succ, powersetCard_self, expect_singleton, hit, add_zero, e]
      have eq (X) (hx : X ∈ W.powersetCard n) : X.card = n := (mem_powersetCard.mp hx).2
      trans 𝔼 X ∈ W.powersetCard n, ∑ i ∈ range (n+1), 𝔼 T ∈ X.powersetCard i, f T
      · rw [expect_sum_comm]
        exact sum_congr rfl fun i hi => (mittel_mittel (Nat.le_of_lt_succ (mem_range.mp hi)) le f).symm
      · exact expect_congr rfl fun X hx => by rw [eq X hx]
    rw [mid]
    refine expect_le (powersetCard_nonempty.mpr le) ?_
    intro X hx
    obtain ⟨xw, eq⟩ := mem_powersetCard.mp hx
    exact ih n (by omega) (fun T tx => last T (tx.trans xw)) eq

theorem spiegel_rang (f : Finset α → ℚ) (hi : i ≤ W.card) :
    (𝔼 X ∈ W.powersetCard i, f (W \ X)) =
    (𝔼 T ∈ W.powersetCard (W.card-i), f T) := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_powersetCard, card_powersetCard,
    Nat.choose_symm hi]
  congr 1
  apply sum_bij' (fun X _ => W \ X) (fun X _ => W \ X)
  · intro X h
    obtain ⟨xw,eq⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset xw, eq]⟩
  · intro X h
    obtain ⟨xw,eq⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset xw, eq, Nat.sub_sub_self hi]⟩
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ _ => rfl

theorem gang_spiegel (W : Finset α) (f : Finset α → ℚ) :
    gang W (fun X => f (W \ X)) = gang W f := by
  unfold gang
  rw [← sum_range_reflect (fun i => 𝔼 T ∈ W.powersetCard i, f T) (W.card+1)]
  refine sum_congr rfl ?_
  intro i hi
  simp only [Nat.add_sub_cancel]
  exact spiegel_rang f (Nat.le_of_lt_succ (mem_range.mp hi))

theorem von_innen {r : ℕ} (a : r ≤ i) (b : i + r ≤ n) : n.choose r ≤ n.choose i := by
  have up (s : ℕ) (rs : r ≤ s) (sn : s ≤ n/2) : n.choose r ≤ n.choose s := by
    induction rs with
    | refl => exact le_rfl
    | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : i ≤ n/2
  · exact up i a h
  · rw [← Nat.choose_symm (show i ≤ n by omega)]
    exact up _ (by omega) (by omega)

end ZL
