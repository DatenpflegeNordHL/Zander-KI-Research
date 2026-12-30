/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLQuer

open Finset
open scoped BigOperators
namespace ZL
variable {d k B K D F m n : ℕ} {X Y : Finset (Fin d)} {E : Finset (Finset (Fin d))}
  {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)} {t : Liste} {r ρ : ℚ}

def PruefQ (K m n D F : ℕ) (t : Liste) (r ρ : ℚ) : Prop :=
  let z := ((min m n:ℕ):ℚ)
  0 < r ∧ r ≤ z ∧ 0 ≤ ρ ∧ D*r^2 ≤ m*(t.a:ℚ) ∧
  0 < 1 - t.L*(D*(r/m)+F*(r/n)) ∧
  (K * (2*z) * (r/z)^2 + (10+t.V) * (19/50) * (2*z) * (r/z) + (5+t.V)*5) ≤
    ρ * r^2 * (1 - t.L*(D*(r/m)+F*(r/n)))

instance : Decidable (PruefQ K m n D F t r ρ) := by unfold PruefQ; dsimp; infer_instance

theorem Minimal.q_anteil (a : Minimal B c P L) (dis : Disjoint X Y) (q : Quer X Y E)
    (arm : Karg K c L (X ∪ Y)) (kh : 18 ≤ K) (kl : K ≤ 65)
    (lim : ∀ b ∈ L, Grad Y (fach c E b) D ∧ Grad X (fach c E b) F)
    (mx : m ≤ X.card) (ny : n ≤ Y.card) (ok : t.ok) (test : PruefQ K m n D F t r ρ) :
    (E.card:ℚ) ≤ ρ * X.card * Y.card := by
  obtain ⟨rp,rz,_,ma,jp,preis⟩ := test
  let z := ((min m n:ℕ):ℚ)
  let u := (X.card:ℚ)
  let v := (Y.card:ℚ)
  have zp : 0 < z := rp.trans_le rz
  have zm : z ≤ m := by unfold z; exact_mod_cast min_le_left _ _
  have zn : z ≤ n := by unfold z; exact_mod_cast min_le_right _ _
  have mp := zp.trans_le zm
  have np := zp.trans_le zn
  have mu : (m:ℚ) ≤ u := by unfold u; exact_mod_cast mx
  have nv : (n:ℚ) ≤ v := by unfold v; exact_mod_cast ny
  have up := mp.trans_le mu
  have vp := np.trans_le nv
  let p (x : Fin d) : ℚ := if x ∈ X then z/u else z/v
  have xx (x) (hx : x ∈ X) : p x = z/u := ite_eq_left hx
  have yy (y) (hy : y ∈ Y) : p y = z/v := ite_eq_right (fun hx => disjoint_left.mp dis hx hy)
  have hp : Zul (X ∪ Y) p := by
    intro x h
    rcases mem_union.mp h with hx|hy
    · rw [xx x hx]
      exact ⟨by positivity, (div_le_one up).mpr (zm.trans mu)⟩
    · rw [yy x hy]
      exact ⟨by positivity, (div_le_one vp).mpr (zn.trans nv)⟩
  have s : ∑ x ∈ X ∪ Y, p x = 2*z := by
    rw [sum_union dis,sum_congr rfl xx, sum_congr rfl yy, sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul, mul_div_cancel₀ _ up.ne', mul_div_cancel₀ _ vp.ne',two_mul]
  let w (x) := p x * (r/z)
  have px (x) (hx : x ∈ X) : w x = r/u := by unfold w; rw [xx x hx]; field_simp
  have py (y) (hy : y ∈ Y) : w y = r/v := by unfold w; rw [yy y hy]; field_simp
  have ein (e) (he : e ∈ E) : (∏ x ∈ e, (p x * (r/z))) = r/u*(r/v) := q.ein dis px py he
  have mass (b) (hb : b ∈ L) : (fach c E b).card * (r/u*(r/v)) ≤ t.a := by
    have le : ((fach c E b).card:ℚ) ≤ v * D := by
      unfold v
      exact_mod_cast (q.symm.mono (filter_subset _ _)).zahl (lim b hb).1
    have bd : D*r^2 ≤ u*(t.a:ℚ) := ma.trans (by gcongr)
    calc
      _ ≤ v * D * (r/u*(r/v)) := mul_le_mul_of_nonneg_right le (by positivity)
      _ ≤ _ := by field_simp; linarith only [bd]
  have rand (b) (hb : b ∈ L) :
      Randwert (X ∪ Y) w (fach c E b) (D*(r/m)+F*(r/n)) := by
    apply (q.mono (filter_subset _ _)).rand dis px py (by positivity) (by positivity)
      (lim b hb).2 (lim b hb).1
    gcongr
  have val := a.stein (t.stein ok) (q.sub dis) arm kh kl hp (div_pos rp zp)
    ((div_le_one zp).mpr rz) (by positivity) ein mass rand
  rw [s] at val
  have h := (mul_le_mul_iff_left₀ jp).mp (val.trans preis)
  change _ ≤ ρ * u * v
  field_simp at h
  linarith only [h]

end ZL
