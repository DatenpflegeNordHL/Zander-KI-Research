/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLBogenSumme

open Finset
open scoped BigOperators
namespace ZL
variable {d n : ℕ} {W : Finset (Fin d)} {E : Finset (Finset (Fin d))}

theorem bogen_zahl {x y a b m g h : ℚ} (xp : 0 ≤ x) (yp : 0 ≤ y)
    (ap : 0 ≤ a) (mh : m ≤ h)
    (sum : a + b ≤ m^2) (cauchy : (2*m)^2 ≤ x * (a + 2*m))
    (grad : y*x ≤ g + 4*y) (fehler : 2*y*x*h ≤ 1/50) :
    -(1/50) ≤ 3*(a*(g/3)) - 4*(b*y) := by
  have h1 := mul_le_mul_of_nonneg_left sum yp
  have h2 := mul_le_mul_of_nonneg_left cauchy yp
  have h3 := mul_le_mul_of_nonneg_right grad ap
  have h4 := mul_le_mul_of_nonneg_left mh (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) yp) xp)
  linarith only [h1,h2,h3,h4,fehler]

theorem bogen_test (n : ℕ) (hn : n = 76000 ∨ n = 120000) :
    anteil 6 n 4 * n ≤ 3 * anteil 6 n 3 + 4 * anteil 6 n 4 ∧
    2 * anteil 6 n 4 * n * (n.choose 2 : ℚ) ≤ 1/50 := by
  unfold anteil
  simp only [bin_eq]
  rcases hn with rfl|rfl <;> decide +kernel

theorem bogen_unten (sub : E ⊆ W.powersetCard 2) (hn : W.card = 76000 ∨ W.card = 120000) :
    -(1/50) ≤ 𝔼 T ∈ W.powersetCard 6, zusatz (auf E T) := by
  have wn : 6 ≤ W.card := by omega
  unfold zusatz
  rw [expect_sub_distrib,← mul_expect,← mul_expect,bogen_mittel sub (by decide : 3 ≤ 6) wn,
    bogen_mittel sub (by decide : 4 ≤ 6) wn]
  obtain ⟨step,er⟩ := bogen_test _ hn
  have cp := card_le_card sub
  rw [card_powersetCard] at cp
  have c1 : (bogen E 3 : ℚ) + bogen E 4 ≤ (E.card : ℚ)^2 := by exact_mod_cast bogen_total E
  have c2 : (2*(E.card:ℚ))^2 ≤ W.card * ((bogen E 3 : ℚ) + 2*E.card) := by
    exact_mod_cast bogen_grad sub
  have res := bogen_zahl (Nat.cast_nonneg _) (by unfold anteil; positivity) (Nat.cast_nonneg _)
    (by exact_mod_cast cp) c1 c2 step er
  rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℚ) ≠ 0)] at res
  exact res

end ZL
