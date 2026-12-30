/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLProfilGrad

namespace ZL.Zahl

def Vergleich (a z ρ σ : ℚ) (u v w : ℕ) : Prop :=
  0 < u ∧ 0 < w ∧ (a + ρ * v) * u < (w:ℚ) * (u - σ * u - z)

instance (a z ρ σ : ℚ) (u v w : ℕ) : Decidable (Vergleich a z ρ σ u v w) := by
  unfold Vergleich; infer_instance

theorem Vergleich.unmoeglich {a z ρ σ : ℚ} {u v w x y : ℕ} (h : Vergleich a z ρ σ u v w)
    (pa : 0 ≤ a) (pz : 0 ≤ z) (pr : 0 ≤ ρ) (ux : u ≤ x) (xv : x ≤ v) (wy : w ≤ y)
    (cost : (x:ℚ) * y ≤ a*x + ρ*x^2 + σ*x*y + z*y) : False := by
  obtain ⟨up,wp,lt⟩ := h
  have xp : 0 < (x:ℚ) := by exact_mod_cast up.trans_le ux
  have uq : 0 < (u:ℚ) := by positivity
  have dif : 0 < (u:ℚ) - σ * u - z := by
    by_contra! h
    exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) h).trans
      (by positivity))) lt
  have step := lt.trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast wy : (w:ℚ) ≤ y) dif.le)
  have st := mul_lt_mul_of_pos_right step xp
  have prev := mul_le_mul_of_nonneg_right cost uq.le
  have lo := mul_le_mul_of_nonneg_right (by exact_mod_cast ux : (u:ℚ) ≤ x)
    (by positivity : 0 ≤ z * y)
  have hi := mul_le_mul_of_nonneg_right (by exact_mod_cast xv : (x:ℚ) ≤ v)
    (by positivity : 0 ≤ ρ * x * u)
  linarith only [st,prev,lo,hi]
end ZL.Zahl
