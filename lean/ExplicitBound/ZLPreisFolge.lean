/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLPreisRang

open Finset
namespace ZL
variable {n : ℕ}

theorem binNach (i : ℕ) (h : i ≤ n) :
    (n.choose (i+1) : ℚ) = (n.choose i : ℚ) * (n - (i:ℚ)) / ((i:ℚ)+1) := by
  have eq := Nat.choose_mul (n := n) (Nat.le_succ i)
  rw [Nat.choose_succ_self_right, show i.succ - i = 1 by omega, Nat.choose_one_right] at eq
  have e := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast [Nat.cast_sub h] at e
  exact (eq_div_iff (by positivity)).mpr e

theorem bin234 (h : 4 ≤ n) :
    (n.choose 2 : ℚ) = n*((n:ℚ)-1)/2 ∧
    (n.choose 3 : ℚ) = n*((n:ℚ)-1)*((n:ℚ)-2)/6 ∧
    (n.choose 4 : ℚ) = n*((n:ℚ)-1)*((n:ℚ)-2)*((n:ℚ)-3)/24 := by
  have a : (n.choose 2 : ℚ) = n*((n:ℚ)-1)/2 := by
    rw [binNach 1 (by omega), Nat.choose_one_right]; norm_num
  have b : (n.choose 3 : ℚ) = n*((n:ℚ)-1)*((n:ℚ)-2)/6 := by
    rw [binNach 2 (by omega), a]; push_cast; ring
  refine ⟨a,b,?_⟩
  rw [binNach 3 (by omega), b]; push_cast; ring

theorem vorgaenger (h : 9 ≤ n) :
    ((n:ℚ)-9) * (5 / n.choose 4) + 5 / n.choose 3 +
      5 / n.choose 2 + 5 / n ≤ 5 / ((n:ℚ)-3) := by
  obtain ⟨a,b,c⟩ := bin234 (show 4 ≤ n by omega)
  rw [a,b,c]
  have np : (9:ℚ) ≤ n := by exact_mod_cast h
  have n0 : (0:ℚ) < n := by linarith
  have n1 : 0 < (n:ℚ) - 1 := by linarith
  have n2 : 0 < (n:ℚ) - 2 := by linarith
  have n3 : 0 < (n:ℚ) - 3 := by linarith
  field_simp
  nlinarith only [sq_nonneg ((n:ℚ)*2-29)]

theorem rangfolge (f : ℕ → ℚ)
    (fr : ∀ i, i ≤ 8 → i ≤ n → f i = 0)
    (top : f n ≤ anteilRang n)
    (mid : ∀ i, i < n → f i ≤ 5 / n.choose i) :
    (∑ i ∈ range (n+1), f i) ≤ 21/20 := by
  by_cases hn : n ≤ 8
  · rw [sum_eq_zero (fun i hi => fr i (by have := mem_range.mp hi; omega)
      (by have := mem_range.mp hi; omega))]
    norm_num
  have inner : (∑ i ∈ range (n-9), f (6+i)) ≤ ((n:ℚ)-9) * (5 / n.choose 4) := by
    apply (sum_le_sum (s := range (n-9)) (g := fun _ => 5 / (n.choose 4 : ℚ)) ?_).trans
    · rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_sub (by omega : 9 ≤ n)]
      norm_num
    intro i hi
    have := mem_range.mp hi
    apply (mid _ (by omega : 6+i < n)).trans
    exact div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n))
      (by exact_mod_cast von_innen (by omega : 4 ≤ 6+i) (by omega : 6+i+4 ≤ n))
  have small : (∑ i ∈ range 6, f i) = 0 :=
    sum_eq_zero fun i hi => fr i (by have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega)
  have last (j) (hj : 1 ≤ j) (hnj : j ≤ n) : f (n-j) ≤ 5 / n.choose j := by
    rw [← Nat.choose_symm hnj]
    exact mid _ (by omega)
  have bound : (∑ i ∈ range n, f i) ≤ 5 / ((n:ℚ)-3) := by
    apply le_trans _ (vorgaenger (by omega : 9 ≤ n))
    have end1 := last 1 le_rfl (by omega)
    rw [Nat.choose_one_right] at end1
    conv_lhs => rw [show n = 6+(n-9)+1+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_add, small, zero_add, show 6+(n-9) = n-3 by omega,
      show n-3+1 = n-2 by omega, show n-3+2 = n-1 by omega]
    exact add_le_add (add_le_add (add_le_add inner (last 3 (by omega) (by omega)))
      (last 2 (by omega) (by omega))) end1
  rw [sum_range_succ, add_comm]
  exact (add_le_add top bound).trans (anteil_spaet (by omega))

end ZL
