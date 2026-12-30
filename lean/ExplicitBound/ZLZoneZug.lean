/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLZonePreis

open Finset
open scoped BigOperators
namespace ZL
variable {d k B K : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {W X : Finset (Fin d)} {E : Finset (Finset (Fin d))} {b : Fin k} {z j : ℚ}
  {p : Fin d → ℚ}

theorem Zone.gemittelt (h : Zone K c L H W j) (hp : Zul W p) :
    zug W p (fun X => ((tot c L X \ H).card:ℚ)) ≤ 19/50 * (∑ x ∈ W, p x) + j := by
  apply (hp.mono h.haus).trans
  rw [zug_add,zug_mul,zug_zahl,zug_const]

namespace Minimal
variable (m : Minimal B c P L)
include m
theorem zone_kosten (sub : E ⊆ fremd c H W) (a : Zone K c L H W j)
    (hp : Zul W p) (zp : 0 < z) (zl : z ≤ 1) :
    zug W (fun x => p x * z) (kostenK c L E) ≤
      K * (∑ x ∈ W, p x) * z^2 + 2 * (19/10 * (∑ x ∈ W, p x)) * z + 5*j := by
  let A (t : ℚ) := zug W (fun x => p x * t) (kostenK c L E)
  have schritt (t u : ℚ) (tp : 0 < t) (tl : t ≤ 1) (up : 0 < u) (ul : u ≤ 1) :
      A (t*u) ≤ u^2 * A t + (1-u^2) * (19/10 * (∑ x ∈ W, p x)*t+5*j) := by
    let q := fun x => p x * t
    have hq : Zul W q := hp.skal tp.le tl
    have eq : A (t*u) = zug W q (fun X => zug X (fun _ => u) (kostenK c L E)) := by
      simp only [A,zug_duenn,q,mul_assoc]
    rw [eq]
    apply (hq.mono (fun X _ => m.zone_schritt sub up.le ul X)).trans
    rw [zug_add,zug_mul,zug_mul W q (1-u^2),zug_mul]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by nlinarith)
    have h := a.gemittelt hq
    have ee : ∑ x ∈ W, q x = (∑ x ∈ W, p x) * t := (sum_mul _ _ _).symm
    rw [ee] at h
    linarith only [h]
  have an : A 1 ≤ K * (∑ x ∈ W, p x) + 19/10 * (∑ x ∈ W, p x) + 5*j := by
    simp only [A,mul_one]
    apply (hp.mono (fun _ hx => m.zone_ende sub a.arm a.kh hx)).trans
    rw [zug_add,zug_mul,zug_zahl,zug_mul]
    linarith only [a.gemittelt hp]
  exact duenn_bound (mul_nonneg (by norm_num) (sum_nonneg fun x hx => (hp x hx).1)) an schritt zp zl

theorem zone_tax (sub : E ⊆ fremd c H W) (a : Zone K c L H W j)
    (hp : Zul W p) (zp : 0 < z) (zl : z ≤ 1)
    {v : ℚ} (vp : 0 ≤ v) :
    (∑ b ∈ L, zug W (fun x => p x * z) (fun T => tax v (auf (fach c E b) T).card)) ≤
      K * (∑ x ∈ W, p x) * z^2 + (10+v) * (19/50) * (∑ x ∈ W, p x) * z + (5+v)*j := by
  let q := fun x => p x * z
  have hq : Zul W q := hp.skal zp.le zl
  have einst (T : Finset (Fin d)) :
      (∑ b ∈ L, tax v (auf (fach c E b) T).card) ≤
      kostenK c L E T + v * (tot c L T \ H).card := by
    have e : (∑ b ∈ L, if b ∈ tot c L T \ H then v else 0) = v * (tot c L T \ H).card := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show tot c L T \ H ⊆ L from sdiff_subset.trans sdiff_subset)]
      simp [mul_comm]
    unfold tax kostenK kappe
    rw [sum_add_distrib,← e]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro b hb
    split_ifs with a x
    · exact le_rfl
    · exact False.elim (x (m.viele sub hb a))
    · exact vp
    · exact le_rfl
  rw [← zug_sum W q L (fun T b => tax v (auf (fach c E b) T).card)]
  apply (hq.mono (fun T _ => einst T)).trans
  rw [zug_add,zug_mul]
  have cc := m.zone_kosten sub a hp zp zl
  have h := mul_le_mul_of_nonneg_left (a.gemittelt hq) vp
  have ee : ∑ x ∈ W, q x = (∑ x ∈ W, p x) * z := (sum_mul _ _ _).symm
  rw [ee] at h
  unfold q at *
  linarith only [cc,h]

theorem zone_profil {a v M C q : ℚ} (s : Profil a v M C)
    (sub : E ⊆ fremd c H W) (h : Zone K c L H W j)
    (hp : Zul W p) (zp : 0 < z) (zl : z ≤ 1) (qp : 0 ≤ q)
    (ein : ∀ e ∈ E, ∏ x ∈ e, (p x*z) = q)
    (mu : ∀ b ∈ L, (fach c E b).card * q ≤ a)
    (rand : ∀ b ∈ L, Randwert W (fun x => p x*z) (fach c E b) M) :
    E.card * q * (1-C) ≤ K * (∑ x ∈ W, p x) * z^2 +
      (10+v) * (19/50) * (∑ x ∈ W, p x) * z + (5+v)*j :=
  (m.profil_summe s (sub.trans (filter_subset _ _)) (hp.skal zp.le zl) qp ein mu rand).trans
    (m.zone_tax sub h hp zp zl s.vp)

end Minimal
end ZL
