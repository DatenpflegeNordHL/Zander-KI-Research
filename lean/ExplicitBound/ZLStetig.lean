/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLUnabhaengig
import Mathlib.Algebra.Order.Archimedean.Basic

namespace ZL

theorem duenn_bound {A : ℚ → ℚ} {a b c s : ℚ} (bp : 0 ≤ b)
    (an : A 1 ≤ a+b+c)
    (schritt : ∀ t z : ℚ, 0 < t → t ≤ 1 → 0 < z → z ≤ 1 →
      A (t*z) ≤ z^2 * A t + (1-z^2) * (b*t+c))
    (sp : 0 < s) (sl : s ≤ 1) :
    A s ≤ a*s^2 + 2*b*s + c := by
  by_contra! h
  let e := (A s - (a*s^2 + 2*b*s + c))/(b*s+1)
  have ep : 0 < e := div_pos (by linarith) (by positivity)
  have bound (n : ℕ) (u : ℚ) (su : s ≤ u) (ul : u ≤ 1)
      (step : 1 ≤ u + n * (s*e)) :
      A u ≤ a*u^2 + (2+e)*b*u + c := by
    have base : A 1 ≤ a*1^2 + (2+e)*b*1 + c := by
      nlinarith only [an, bp, mul_nonneg ep.le bp]
    induction n generalizing u with
    | zero =>
      rw [show u = 1 by simpa using le_antisymm ul (by simpa using step)]
      exact base
    | succ n ih =>
      let t := min 1 (u+s*e)
      have up := sp.trans_le su
      have ut : u ≤ t := le_min ul (by nlinarith only [mul_pos sp ep])
      have tp := up.trans_le ut
      have tl : t ≤ 1 := min_le_left _ _
      have tu : t ≤ u*(1+e) := (min_le_right _ _).trans (by nlinarith)
      have nt : 1 ≤ t + n * (s*e) := by
        unfold t
        push_cast at step
        rcases min_choice (1:ℚ) (u+s*e) with h'|h' <;> rw [h']
        · exact le_add_of_nonneg_right (by positivity)
        · linarith only [step]
      let z := u/t
      have zp : 0 < z := div_pos up tp
      have zl : z ≤ 1 := (div_le_one tp).mpr ut
      have eq : t*z = u := mul_div_cancel₀ _ tp.ne'
      have gz : 0 ≤ z*(1+e)-1 := by
        rw [sub_nonneg, show z = u/t from rfl, div_mul_eq_mul_div]
        exact (one_le_div tp).mpr tu
      have aa := schritt t z tp tl zp zl
      have y := mul_le_mul_of_nonneg_left (ih t (su.trans ut) tl nt) (sq_nonneg z)
      have x := mul_nonneg (mul_nonneg (sub_nonneg.mpr zl) gz) (mul_nonneg bp tp.le)
      rw [← eq]
      linarith only [aa, y, x]
  obtain ⟨n, hn⟩ := exists_nat_gt (1/(s*e))
  have bn := bound n s le_rfl sl (by linarith only [sp, (div_lt_iff₀ (mul_pos sp ep)).mp hn])
  have eq : e * (b*s+1) = A s - (a*s^2 + 2*b*s + c) := div_mul_cancel₀ _ (by positivity)
  linarith only [eq,bn,ep]

end ZL
