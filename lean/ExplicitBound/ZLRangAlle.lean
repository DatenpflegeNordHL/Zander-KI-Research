/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRangNeu

open Finset
namespace ZL.RangNeu
variable {n : ℕ}

theorem hoch (h : 48 ≤ n) :
    ((n:ℚ)-7) * (5 / n.choose 4) + 5 / n.choose 3 +
      5 / n.choose 2 + 5 / n ≤ 5 / ((n:ℚ)-3) := by
  obtain ⟨a,b,c⟩ := bin234 (show 4 ≤ n by omega)
  rw [a,b,c]
  have np : (48:ℚ) ≤ n := by exact_mod_cast h
  have n0 : (0:ℚ) < n := by linarith
  have n1 : 0 < (n:ℚ) - 1 := by linarith
  have n2 : 0 < (n:ℚ) - 2 := by linarith
  have n3 : 0 < (n:ℚ) - 3 := by linarith
  field_simp
  nlinarith only [mul_nonneg (show (0:ℚ) ≤ n-29 by linarith) n0.le]

theorem folge (f : ℕ → ℚ)
    (fr : ∀ i, i < 4 → i ≤ n → f i = 0)
    (top : f n ≤ gew n)
    (genau : ∀ i, i < n → f i ≤ gew i * w i n) :
    (∑ i ∈ range (n+1), f i) ≤ 21/20 := by
  by_cases hn : n < 48
  · apply le_trans _ (bis _ hn)
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rcases lt_or_eq_of_le (show i ≤ n by omega) with h|rfl
    · exact genau _ h
    · simpa [w, min_eq_left (by norm_num : (1:ℚ) ≤ 5)] using top
  replace hn := not_lt.mp hn
  have mid (i) (hi : i < n) : f i ≤ 5 / n.choose i := by
    exact (genau _ hi).trans ((mul_le_of_le_one_left (by unfold w; positivity) (klein _)).trans
      (min_le_right _ _))
  have inner : (∑ i ∈ range (n-7), f (4+i)) ≤ ((n:ℚ)-7) * (5 / n.choose 4) := by
    apply (sum_le_sum (s := range (n-7)) (g := fun _ => 5 / (n.choose 4 : ℚ)) ?_).trans
    · rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_sub (by omega : 7 ≤ n)]
      norm_num
    intro i hi
    have := mem_range.mp hi
    apply (mid _ (by omega : 4+i < n)).trans
    exact div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n))
      (by exact_mod_cast von_innen (by omega : 4 ≤ 4+i) (by omega : 4+i+4 ≤ n))
  have small : (∑ i ∈ range 4, f i) = 0 :=
    sum_eq_zero fun i hi => fr i (by have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega)
  have last (j) (hj : 1 ≤ j) (hnj : j ≤ n) : f (n-j) ≤ 5 / n.choose j := by
    rw [← Nat.choose_symm hnj]
    exact mid _ (by omega)
  have bound : (∑ i ∈ range n, f i) ≤ 5 / ((n:ℚ)-3) := by
    apply le_trans _ (hoch hn)
    have end1 := last 1 le_rfl (by omega)
    rw [Nat.choose_one_right] at end1
    conv_lhs => rw [show n = 4+(n-7)+1+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_add, small, zero_add, show 4+(n-7) = n-3 by omega,
      show n-3+1 = n-2 by omega, show n-3+2 = n-1 by omega]
    exact add_le_add (add_le_add (add_le_add inner (last 3 (by omega) (by omega)))
      (last 2 (by omega) (by omega))) end1
  rw [sum_range_succ, add_comm]
  rw [spaet hn] at top
  exact (add_le_add top bound).trans (anteil_spaet (by omega))

end ZL.RangNeu
