/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLProfilTest
import ExplicitBound.ZLGradQ

open Finset
namespace ZL
variable {d k B K D F m n : ℕ} {W X Y : Finset (Fin d)} {E : Finset (Finset (Fin d))}
  {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)} {t : Nummer} {j r ρ : ℚ}

theorem Randwert.groesser {M R : ℚ} {p : Fin d → ℚ} (h : Randwert W p E M) (l : M ≤ R) :
    Randwert W p E R := by
  intro e he
  obtain ⟨x,y,h,r⟩ := h e he
  exact ⟨x,y,h,r.trans l⟩

def TestP (K n D : ℕ) (t : Nummer) (j r ρ : ℚ) : Prop :=
  0 < r ∧ r ≤ n ∧ 0 ≤ ρ ∧ D*r^2 ≤ 2*n*(t.a:ℚ) ∧
  (2*D*r/n) ≤ t.M ∧ 0 < 1 - t.C ∧
  2 * (K * (n:ℚ) * (r/n)^2 + (10+t.V) * (19/50) * n * (r/n) + (5+t.V)*j) ≤
    ρ * r^2 * (1 - t.C)

instance : Decidable (TestP K n D t j r ρ) := by unfold TestP; infer_instance

theorem Minimal.p_profil (m : Minimal B c P L) (eth : E ⊆ fremd c H W)
    (h : Zone K c L H W j)
    (lim : ∀ b ∈ L, Grad W (fach c E b) D)
    (nw : n ≤ W.card) (test : TestP K n D t j r ρ) :
    2 * (E.card:ℚ) ≤ ρ * W.card^2 := by
  obtain ⟨rp,rn,_,ma,mr,jp,preis⟩ := test
  have sub : E ⊆ W.powersetCard 2 := eth.trans (filter_subset _ _)
  let u := (W.card:ℚ)
  have np := rp.trans_le rn
  have nu : (n:ℚ) ≤ u := by unfold u; exact_mod_cast nw
  have up := np.trans_le nu
  let p (_ : Fin d) : ℚ := n/u
  have hp : Zul W p := fun _ _ => ⟨div_nonneg np.le up.le, (div_le_one up).mpr nu⟩
  have s : ∑ x ∈ W, p x = n := by
    simp only [p,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ up.ne'
  have eq (x) : p x * (r/n) = r/u := by unfold p; field_simp
  have ein (e) (he : e ∈ E) : (∏ x ∈ e, (p x * (r/n))) = (r/u)^2 := by
    simp_rw [eq,prod_const,(mem_powersetCard.mp (sub he)).2]
  have mu (b) (hb : b ∈ L) : (fach c E b).card * (r/u)^2 ≤ t.a := by
    have le : ((fach c E b).card:ℚ)*2 ≤ u * D := by
      unfold u
      exact_mod_cast doppelt_grad (Subset.trans (filter_subset _ _) sub) (lim b hb)
    have bd : D*r^2 ≤ 2*u*(t.a:ℚ) := ma.trans (by gcongr)
    calc
      _ ≤ u * D / 2 * (r/u)^2 := mul_le_mul_of_nonneg_right (by linarith only [le]) (sq_nonneg _)
      _ ≤ _ := by field_simp; linarith only [bd]
  have rand (b) (hb : b ∈ L) : Randwert W (fun x => p x * (r/n)) (fach c E b) (2*D*r/n) := by
    let G := fach c E b
    have gw : G ⊆ W.powersetCard 2 := Subset.trans (filter_subset _ _) sub
    have le (x) (hx : x ∈ W) :
        zug W (fun x => p x * (r/n)) (fun T => ((strahl G x T).card : ℚ)) ≤ D * (r/n) := by
      rw [strahl_mittel gw _ (q := r/u) (fun _ _ _ y _ _ => eq y)]
      exact mul_le_mul (by exact_mod_cast lim b hb x hx)
        (div_le_div_of_nonneg_left rp.le np nu) (by positivity) (by positivity)
    intro e he
    obtain ⟨ew,ce⟩ := mem_powersetCard.mp (gw he)
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp ce
    refine ⟨x,y,rfl,?_⟩
    exact (add_le_add (le x (ew (by simp))) (le y (ew (by simp)))).trans (by ring_nf; exact le_rfl)
  have val := m.zone_profil t.richtig eth h hp (div_pos rp np) ((div_le_one np).mpr rn)
    (sq_nonneg _) ein mu (fun b hb => (rand b hb).groesser mr)
  rw [s] at val
  have h := (mul_le_mul_of_nonneg_left val (by norm_num : (0:ℚ) ≤ 2)).trans preis
  rw [← mul_assoc,← mul_assoc] at h
  have a := (mul_le_mul_iff_left₀ jp).mp h
  change _ ≤ ρ * u^2
  field_simp at a
  rwa [mul_comm ρ]

def TestQ (K m n D F : ℕ) (t : Nummer) (j r ρ : ℚ) : Prop :=
  let z := ((min m n:ℕ):ℚ)
  0 < r ∧ r ≤ z ∧ 0 ≤ ρ ∧ D*r^2 ≤ m*(t.a:ℚ) ∧
  (D*(r/m)+F*(r/n)) ≤ t.M ∧ 0 < 1 - t.C ∧
  (K * (2*z) * (r/z)^2 + (10+t.V) * (19/50) * (2*z) * (r/z) + (5+t.V)*j) ≤
    ρ * r^2 * (1 - t.C)

instance : Decidable (TestQ K m n D F t j r ρ) := by unfold TestQ; dsimp; infer_instance

theorem Minimal.q_profil (a : Minimal B c P L) (dis : Disjoint X Y) (q : Quer X Y E)
    (eth : E ⊆ fremd c H (X ∪ Y)) (h : Zone K c L H (X ∪ Y) j)
    (lim : ∀ b ∈ L, Grad Y (fach c E b) D ∧ Grad X (fach c E b) F)
    (mx : m ≤ X.card) (ny : n ≤ Y.card) (test : TestQ K m n D F t j r ρ) :
    (E.card:ℚ) ≤ ρ * X.card * Y.card := by
  obtain ⟨rp,rz,_,ma,mr,jp,preis⟩ := test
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
  have val := a.zone_profil t.richtig eth h hp (div_pos rp zp)
    ((div_le_one zp).mpr rz) (by positivity) ein mass (fun b hb => (rand b hb).groesser mr)
  rw [s] at val
  have h := (mul_le_mul_iff_left₀ jp).mp (val.trans preis)
  change _ ≤ ρ * u * v
  field_simp at h
  linarith only [h]

end ZL
