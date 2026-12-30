/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLHarm

open Finset
open scoped BigOperators
namespace ZL
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {W : Finset α} {L : Finset β}
  {H : Finset α → Finset β} {r : ℕ} {f : Finset α → β → ℚ} {g : α → ℚ}

omit [DecidableEq α] in
theorem mittel_einzel (W : Finset α) (g : α → ℚ) :
    (𝔼 T ∈ W.powersetCard 1, ∑ X ∈ T, g X) = (∑ X ∈ W, g X) / (W.card:ℚ) := by
  rw [expect_eq_sum_div_card, card_powersetCard, Nat.choose_one_right, powersetCard_one, sum_map]
  simp

theorem mittel_inhalt (g : α → ℚ) (hr : 1 ≤ r) (rw' : r ≤ W.card) :
    (𝔼 T ∈ W.powersetCard r, ∑ X ∈ T, g X) = (∑ X ∈ W, g X) / (W.card:ℚ) * r := by
  have h := mittel_summe hr rw' (fun T => ∑ X ∈ T, g X)
  rw [Nat.choose_one_right, mittel_einzel, mul_comm] at h
  simpa only [powersetCard_one, sum_map, Function.Embedding.coeFn_mk, sum_singleton] using h

theorem Abzug.einzel (h : Abzug W L H 1 f (fun q => 5/(q:ℚ))) (ne : W.Nonempty)
    {a b z : ℚ} (bn : 0 ≤ b)
    (basis : ∀ T ∈ W.powersetCard 1, (∑ X ∈ T, g X) ≤ ∑ t ∈ L \ H T, f T t)
    (ende : rest L 1 f W (H W) + 5/(W.card:ℚ) * (H W).card ≤ z/W.card)
    (innen : ∀ r, 1 ≤ r → r ≤ W.card → (𝔼 T ∈ W.powersetCard r, ((H T).card : ℚ)) ≤
      a/W.card * r + b) :
    (∑ X ∈ W, g X) ≤ z + 5 * a * harm (W.card-1) + 5 * b * W.card := by
  have pos : (0:ℚ) < W.card := by exact_mod_cast card_pos.mpr ne
  have proof := h.summe (s := 0) (A := blockRest (a/W.card) b (z/W.card) W.card)
    (g := fun T => ∑ X ∈ T, g X) (card_pos.mpr ne) (by
      intro T ht D hd
      have deq := eq_of_subset_of_card_le hd.1 (by simpa using hd.2.2)
      exact deq ▸ basis T ht) (by
      simpa [ausfall, blockRest] using ende) (by
      intro q hq qw
      have down : 0 ≤ 5/(q:ℚ) - 5/((q:ℚ)+1) := sub_nonneg.mpr
        (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hq) (by linarith))
      simp only [ausfall, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
      have e := innen (q+1) (by omega) qw
      push_cast at e
      exact (add_le_add_right (mul_le_mul_of_nonneg_left e down) _).trans
        (blockSchritt _ _ _ _ _ hq).le)
  rw [mittel_einzel, div_le_iff₀ pos] at proof
  apply proof.trans
  rw [blockRest, Nat.sub_self, harm, Nat.cast_one, sub_zero, div_one]
  field_simp
  linarith

end ZL
