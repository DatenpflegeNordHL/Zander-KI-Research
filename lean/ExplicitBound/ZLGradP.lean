/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLSteinZahl

open Finset
open scoped BigOperators
namespace ZL
variable {d k B K D n : ℕ} {W : Finset (Fin d)} {E : Finset (Finset (Fin d))}
  {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)} {t : Liste} {r ρ : ℚ}

theorem doppelt_grad (sub : E ⊆ W.powersetCard 2) (grad : Grad W E D) :
    E.card * 2 ≤ W.card * D := by
  apply card_mul_le_card_mul (fun f y => y ∈ f)
  · intro f hf
    obtain ⟨fw,fs⟩ := mem_powersetCard.mp (sub hf)
    rw [← fs]
    exact card_le_card fun _ h => mem_filter.mpr ⟨fw h,h⟩
  · exact grad

def PruefP (K n D : ℕ) (t : Liste) (r ρ : ℚ) : Prop :=
  0 < r ∧ r ≤ n ∧ 0 ≤ ρ ∧ D*r^2 ≤ 2*n*(t.a:ℚ) ∧
  0 < 1 - t.L*(2*D*r/n) ∧
  2 * (K * (n:ℚ) * (r/n)^2 + (10+t.V) * (19/50) * n * (r/n) + (5+t.V)*5) ≤
    ρ * r^2 * (1 - t.L*(2*D*r/n))

instance : Decidable (PruefP K n D t r ρ) := by unfold PruefP; infer_instance

theorem Minimal.p_anteil (m : Minimal B c P L) (sub : E ⊆ W.powersetCard 2)
    (arm : Karg K c L W) (kh : 18 ≤ K) (kl : K ≤ 65)
    (lim : ∀ b ∈ L, Grad W (fach c E b) D)
    (nw : n ≤ W.card) (ok : t.ok) (test : PruefP K n D t r ρ) :
    2 * (E.card:ℚ) ≤ ρ * W.card^2 := by
  obtain ⟨rp,rn,_,ma,jp,preis⟩ := test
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
  have val := m.stein (t.stein ok) sub arm kh kl hp (div_pos rp np) ((div_le_one np).mpr rn)
    (sq_nonneg _) ein mu rand
  rw [s] at val
  have h := (mul_le_mul_of_nonneg_left val (by norm_num : (0:ℚ) ≤ 2)).trans preis
  rw [← mul_assoc,← mul_assoc] at h
  have a := (mul_le_mul_iff_left₀ jp).mp h
  change _ ≤ ρ * u^2
  field_simp at a
  rwa [mul_comm ρ]

end ZL
