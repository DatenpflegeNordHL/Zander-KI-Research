/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKappenZug

open Finset
open scoped BigOperators
namespace ZL
variable {d k B K : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {W X : Finset (Fin d)} {E : Finset (Finset (Fin d))} {b : Fin k} {z : ℚ}
  {p : Fin d → ℚ}

theorem Zul.skal (hp : Zul W p) (zp : 0 ≤ z) (zl : z ≤ 1) : Zul W (fun x => p x * z) :=
  fun x hx => ⟨mul_nonneg (hp x hx).1 zp,(mul_le_mul_of_nonneg_right (hp x hx).2 zp).trans (by simpa using zl)⟩

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem zug_tot (arm : Karg K c L W) (kl : K ≤ 65) (hp : Zul W p) :
    zug W p (fun X => ((tot c L X).card:ℚ)) ≤ 19/50 * (∑ x ∈ W, p x) + 5 := by
  calc
    _ ≤ zug W p (fun X => 19/50 * (X.card:ℚ) + 5) := by
        exact hp.mono fun X xw => m.lokal_h fun h =>
          (arm X xw (by omega)).trans (Nat.mul_le_mul_right _ kl)
    _ = _ := by rw [zug_add, zug_mul, zug_zahl, zug_const]

theorem zug_kosten (sub : E ⊆ W.powersetCard 2) (arm : Karg K c L W)
    (kh : 18 ≤ K) (kl : K ≤ 65) (hp : Zul W p) (zp : 0 < z) (zl : z ≤ 1) :
    zug W (fun x => p x * z) (kostenK c L E) ≤
      K * (∑ x ∈ W, p x) * z^2 + 2 * (19/10 * (∑ x ∈ W, p x)) * z + 25 := by
  let A (t : ℚ) := zug W (fun x => p x * t) (kostenK c L E)
  have schritt (t u : ℚ) (tp : 0 < t) (tl : t ≤ 1) (up : 0 < u) (ul : u ≤ 1) :
      A (t*u) ≤ u^2 * A t + (1-u^2) * (19/10 * (∑ x ∈ W, p x)*t+25) := by
    let q := fun x => p x * t
    have hq : Zul W q := hp.skal tp.le tl
    have eq : A (t*u) = zug W q (fun X => zug X (fun _ => u) (kostenK c L E)) := by
      simp only [A,zug_duenn,q,mul_assoc]
    rw [eq]
    apply (hq.mono (fun X _ => m.zug_schritt sub up.le ul X)).trans
    rw [zug_add,zug_mul,zug_mul W q (1-u^2),zug_mul]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by nlinarith)
    have h := m.zug_tot arm kl hq
    have ee : ∑ x ∈ W, q x = (∑ x ∈ W, p x) * t := (sum_mul _ _ _).symm
    rw [ee] at h
    linarith only [h]
  have an : A 1 ≤ K * (∑ x ∈ W, p x) + 19/10 * (∑ x ∈ W, p x) + 25 := by
    simp only [A,mul_one]
    apply (hp.mono (fun _ hx => m.kosten_ende sub arm kh hx)).trans
    rw [zug_add,zug_mul,zug_zahl,zug_mul]
    linarith only [m.zug_tot arm kl hp]
  exact duenn_bound (mul_nonneg (by norm_num) (sum_nonneg fun x hx => (hp x hx).1)) an schritt zp zl

def tax (v : ℚ) (i : ℕ) : ℚ := (min 5 i:ℕ) + if 5 < i then v else 0

theorem zug_tax (sub : E ⊆ W.powersetCard 2) (arm : Karg K c L W)
    (kh : 18 ≤ K) (kl : K ≤ 65) (hp : Zul W p) (zp : 0 < z) (zl : z ≤ 1)
    {v : ℚ} (vp : 0 ≤ v) :
    (∑ b ∈ L, zug W (fun x => p x * z) (fun T => tax v (auf (fach c E b) T).card)) ≤
      K * (∑ x ∈ W, p x) * z^2 + (10+v) * (19/50) * (∑ x ∈ W, p x) * z + (5+v)*5 := by
  let q := fun x => p x * z
  have hq : Zul W q := hp.skal zp.le zl
  have einst (T : Finset (Fin d)) :
      (∑ b ∈ L, tax v (auf (fach c E b) T).card) ≤
      kostenK c L E T + v * (tot c L T).card := by
    have e : (∑ b ∈ L, if b ∈ tot c L T then v else 0) = v * (tot c L T).card := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show tot c L T ⊆ L from sdiff_subset)]
      simp [mul_comm]
    unfold tax kostenK kappe
    rw [sum_add_distrib,← e]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro b hb
    split_ifs with a x
    · exact le_rfl
    · exact False.elim (a.not_ge ((paarTreffer (c := c) sub b T).le.trans
        (m.beste_le (mem_sdiff.mpr ⟨hb,x⟩))))
    · exact vp
    · exact le_rfl
  rw [← zug_sum W q L (fun T b => tax v (auf (fach c E b) T).card)]
  apply (hq.mono (fun T _ => einst T)).trans
  rw [zug_add,zug_mul]
  have cc := m.zug_kosten sub arm kh kl hp zp zl
  have h := mul_le_mul_of_nonneg_left (m.zug_tot arm kl hq) vp
  have ee : ∑ x ∈ W, q x = (∑ x ∈ W, p x) * z := (sum_mul _ _ _).symm
  rw [ee] at h
  unfold q at *
  linarith only [cc,h]

end Minimal
end ZL
