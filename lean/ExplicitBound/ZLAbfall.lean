/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLAbzug
import Mathlib.Tactic.LinearCombination

open Finset
open scoped BigOperators
namespace ZL
variable {i r q p : ℕ} {a u : ℚ}

theorem abfall (ii : 2 ≤ i) (iq : i ≤ q) (an : 0 ≤ a)
    (hu : u ≤ ((q:ℚ)+1+p)/2) :
    ((q:ℚ)+1+p) * (a / (q+1).choose i) +
      (a / q.choose i - a / (q+1).choose i) * u ≤
    ((q:ℚ)+p) * (a / q.choose i) := by
  have qp : (0:ℚ) < q.choose i := by exact_mod_cast Nat.choose_pos iq
  have sp : (0:ℚ) < (q+1).choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ q+1)
  have rel : (q.choose i : ℚ) * (q+1) = ((q+1).choose i : ℚ) * (q+1-i) := by
    have eq := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq q i)
    push_cast [Nat.cast_sub (by omega : i ≤ q+1)] at eq
    exact eq
  have down : a / (q+1).choose i ≤ a / q.choose i :=
    div_le_div_of_nonneg_left an qp (by exact_mod_cast Nat.choose_le_choose i (Nat.le_succ q))
  have ratio : ((q:ℚ)+1) * (a / (q+1).choose i) = ((q:ℚ)+1-i) * (a / q.choose i) := by
    field_simp
    linear_combination a * rel
  have price := mul_le_mul_of_nonneg_right (show (2:ℚ) ≤ i by exact_mod_cast ii)
    (div_nonneg an qp.le)
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr down),
    mul_le_mul_of_nonneg_left down (Nat.cast_nonneg (α := ℚ) p), ratio, price]

def paargewicht (r q : ℕ) : ℚ := 5 * (r.choose 2 : ℚ) / q.choose 2

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {W : Finset α} {L : Finset β}
  {H : Finset α → Finset β} {f : Finset α → β → ℚ} {g : Finset α → ℚ} {z : ℚ}

theorem Abzug.paare (h : Abzug W L H r f (paargewicht r)) (ir : 2 ≤ r) (rw' : r ≤ W.card)
    (halb : ∀ X ⊆ W, r ≤ X.card → 2 * (H X).card ≤ X.card)
    (basis : ∀ T ∈ W.powersetCard r, g T ≤ ∑ b ∈ L \ H T, f T b)
    (ende : rest L r f W (H W) + paargewicht r W.card * (H W).card ≤
        W.card * paargewicht r W.card + z) :
    (𝔼 T ∈ W.powersetCard r, g T) ≤ 5 * r + z := by
  have rp : (0:ℚ) < r.choose 2 := by exact_mod_cast Nat.choose_pos ir
  have eq : paargewicht r r = 5 := by unfold paargewicht; field_simp
  rw [mul_comm (5:ℚ), ← eq]
  apply h.summe (s := 0) (A := fun q => (q:ℚ) * paargewicht r q + z) rw'
  · intro T ht D hd
    have deq := eq_of_subset_of_card_le hd.1 (by simpa using hd.2.2)
    exact deq ▸ basis T ht
  · simpa only [ausfall, Nat.sub_zero] using ende
  · intro q rq qw
    have bound : (𝔼 X ∈ W.powersetCard (q+1), ausfall H 0 X) ≤ ((q:ℚ)+1+↑(0:ℕ))/2 := by
      apply expect_le (powersetCard_nonempty.mpr qw)
      intro X hx
      obtain ⟨sub, card⟩ := mem_powersetCard.mp hx
      have hh := halb X sub (by omega)
      simp only [ausfall, Nat.sub_zero, Nat.cast_zero, add_zero]
      rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2)]
      exact_mod_cast (show (H X).card * 2 ≤ q+1 by omega)
    have h' := abfall le_rfl (ir.trans rq) (by positivity : 0 ≤ 5 * (r.choose 2 : ℚ)) bound
    simp only [Nat.cast_zero, add_zero] at h'
    rw [Nat.cast_add, Nat.cast_one, add_right_comm, add_le_add_iff_right]
    exact h'

end ZL
