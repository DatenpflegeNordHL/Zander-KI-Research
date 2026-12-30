/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLAnker

open Finset
open scoped BigOperators
namespace ZL
variable {d k B i n : ℕ} {c : Finset (Fin d) → Fin k} {P L R : Finset (Fin k)}
  {X W : Finset (Fin d)} {b : Fin k}

theorem lebend_rang (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (W : Finset (Fin d))
    (ii : 2 ≤ i) :
    (𝔼 T ∈ W.powersetCard i, zaehlt c (L \ tot c L W) T) ≤ (masse c L W : ℚ) / W.card.choose i := by
  let G := (W.powersetCard i).filter fun X => c X ∈ L \ tot c L W
  have le : G.card ≤ masse c L W := by
    rw [card_eq_sum_card_fiberwise (f := c) (t := L \ tot c L W)
      (fun X (h : X ∈ G) => (mem_filter.mp h).2)]
    apply sum_le_sum
    intro b _
    apply Treffer.le
    have prop (T) (ht : T ∈ G) := mem_powersetCard.mp (mem_filter.mp ht).1
    refine ⟨fun T ht => ⟨(mem_filter.mp ht).2, (prop T (mem_filter.mp ht).1).1⟩,
      fun T ht => ii.trans (prop T (mem_filter.mp ht).1).2.ge, ?_⟩
    exact fun T ht U hu sub => eq_of_subset_of_card_le sub
      ((prop U (mem_filter.mp hu).1).2.le.trans (prop T (mem_filter.mp ht).1).2.ge)
  apply (expect_le_expect (s := W.powersetCard i)
    (g := fun T => if c T ∈ L \ tot c L W then (1:ℚ) else 0) ?_).trans
  · rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)
  intro T _
  unfold zaehlt
  split
  · exact anteil_eins _
  · exact le_rfl

theorem rand_bezahlt (h : 46 ≤ n) :
    ((n:ℚ)-12) * (65 * n / n.choose 4) + 65 * (n:ℚ) / n.choose 3 ≤ 1 := by
  obtain ⟨_,b,c⟩ := bin234 (show 4 ≤ n by omega)
  rw [b,c]
  have np : (46:ℚ) ≤ n := by exact_mod_cast h
  have n0 : (0:ℚ) < n := by linarith
  have n1 : 0 < (n:ℚ) - 1 := by linarith
  have n2 : 0 < (n:ℚ) - 2 := by linarith
  have n3 : 0 < (n:ℚ) - 3 := by linarith
  field_simp
  have pos : 0 ≤ (n:ℚ)-46 := by linarith
  linarith only [pos, sq_nonneg ((n:ℚ)-46), pow_nonneg pos 3]

theorem rand_summe (h : 46 ≤ n) (f : ℕ → ℚ) (one : ∀ i ≤ n, f i ≤ 1)
    (fr : ∀ i ≤ 8, f i = 0) (bound : ∀ i, 9 ≤ i → i ≤ n → f i ≤ 65*n / (n.choose i : ℚ)) :
    (∑ i ∈ range (n+1), f i) ≤ 4 := by
  have inner : (∑ i ∈ range (n-12), f (9+i)) ≤ ((n:ℚ)-12) * (65 * n / n.choose 4) := by
    apply (sum_le_sum (s := range (n-12)) (g := fun _ => 65*n / (n.choose 4 : ℚ)) ?_).trans
    · rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_sub (by omega : 12 ≤ n)]
      norm_num
    intro i hi
    have := mem_range.mp hi
    apply (bound _ (by omega : 9 ≤ 9+i) (by omega)).trans
    exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n))
      (by exact_mod_cast von_innen (by omega : 4 ≤ 9+i) (by omega : 9+i+4 ≤ n))
  have small : (∑ i ∈ range 9, f i) = 0 :=
    sum_eq_zero fun i hi => fr i (by have := mem_range.mp hi; omega)
  have tail := bound (n-3) (by omega) (by omega)
  rw [Nat.choose_symm (show 3 ≤ n by omega)] at tail
  have vorne : (∑ i ∈ range (n-3), f i) ≤ ((n:ℚ)-12) * (65 * n / n.choose 4) := by
    conv_lhs => rw [show n-3 = 9+(n-12) by omega, sum_range_add, small, zero_add]
    exact inner
  conv_lhs => rw [show n+1 = n-3+1+1+1+1 by omega, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ]
  linarith only [vorne, tail, rand_bezahlt h, one (n-3+1) (by omega),
    one (n-3+2) (by omega), one (n-3+3) (by omega)]

theorem randkosten (h : 46 ≤ W.card) (arm : masse c L W ≤ 65 * W.card) :
    gang W (zaehlt c (L \ tot c L W)) ≤ 4 := by
  apply rand_summe h
  · intro i ix
    apply expect_le (powersetCard_nonempty.mpr ix)
    intro T _
    unfold zaehlt
    split
    · exact anteil_eins _
    · norm_num
  · intro i ii
    apply expect_eq_zero
    intro T ht
    unfold zaehlt
    rw [(mem_powersetCard.mp ht).2, anteil_frueh ii, ite_self]
  · intro i ii _
    exact (lebend_rang c L W (by omega : 2 ≤ i)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast arm) (by positivity))

end ZL
