/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLVorrat

open Finset
open scoped BigOperators
namespace ZL
variable {d k B r K : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {W X : Finset (Fin d)} {E : Finset (Finset (Fin d))} {b : Fin k}

def auf (E : Finset (Finset (Fin d))) (X : Finset (Fin d)) :=
  E.filter fun e => e ⊆ X

def kappe (E : Finset (Finset (Fin d))) (X : Finset (Fin d)) : ℚ :=
  (min 5 (auf E X).card : ℕ)

def anteil (r n i : ℕ) : ℚ := (r.choose i : ℚ) / n.choose i

theorem paarmittel (sub : E ⊆ W.powersetCard 2) (ir : 2 ≤ r) (rw' : r ≤ W.card) :
    (𝔼 T ∈ W.powersetCard r, ((auf E T).card : ℚ)) = E.card * anteil r W.card 2 := by
  have eq (T : Finset (Fin d)) :
      ((auf E T).card : ℚ) = ∑ e ∈ E, if e ⊆ T then (1:ℚ) else 0 := by
    rw [← sum_filter]
    simp [auf]
  simp_rw [eq]
  rw [expect_sum_comm]
  have h (e) (he : e ∈ E) :
      (𝔼 T ∈ W.powersetCard r, if e ⊆ T then (1:ℚ) else 0) = anteil r W.card 2 := by
    obtain ⟨ew, ce⟩ := mem_powersetCard.mp (sub he)
    rw [einschluss ew (by omega) rw', ce]
    rfl
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

theorem paarTreffer (sub : E ⊆ W.powersetCard 2) (b : Fin k) (X : Finset (Fin d)) :
    Treffer c X b (auf (fach c E b) X) := by
  have e (A) (h : A ∈ auf (fach c E b) X) :
      c A = b ∧ A ⊆ X ∧ A.card = 2 := by
    obtain ⟨hh, ax⟩ := mem_filter.mp h
    obtain ⟨he, eq⟩ := mem_filter.mp hh
    exact ⟨eq, ax, (mem_powersetCard.mp (sub he)).2⟩
  exact ⟨fun A h => ⟨(e A h).1, (e A h).2.1⟩, fun A h => (e A h).2.2.ge,
    fun A h Z hz az => eq_of_subset_of_card_le az ((e Z hz).2.2.le.trans (e A h).2.2.ge)⟩

theorem kappenmittel (sub : E ⊆ W.powersetCard 2) (ir : 2 ≤ r) (rx : r ≤ X.card)
    (b : Fin k) : (𝔼 T ∈ X.powersetCard r, kappe (fach c E b) T) ≤
    beste c X b * anteil r X.card 2 := by
  have sub' : auf (fach c E b) X ⊆ X.powersetCard 2 := by
    intro A h
    obtain ⟨hh, ax⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨ax, (mem_powersetCard.mp (sub (mem_filter.mp hh).1)).2⟩
  calc
    _ ≤ 𝔼 T ∈ X.powersetCard r, ((auf (auf (fach c E b) X) T).card : ℚ) := by
      apply expect_le_expect
      intro T ht
      have inc : auf (fach c E b) T ⊆ auf (auf (fach c E b) X) T := by
        intro A h
        obtain ⟨hh, at'⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh, at'.trans (mem_powersetCard.mp ht).1⟩, at'⟩
      unfold kappe
      exact_mod_cast (min_le_right 5 _).trans (card_le_card inc)
    _ ≤ _ := by
      rw [paarmittel sub' ir rx]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (paarTreffer (c := c) sub b X).le)
        (by unfold anteil; positivity)

theorem Minimal.kappen (m : Minimal B c P L) (sub : E ⊆ W.powersetCard 2)
    (arm : masse c L W ≤ K * W.card) (ir : 2 ≤ r) (rw' : r < W.card) :
    (𝔼 T ∈ W.powersetCard r, ∑ b ∈ L, kappe (fach c E b) T) ≤
      5 * r + (K:ℚ) * W.card * anteil r W.card 2 := by
  let H (X : Finset (Fin d)) := if X.card = r then ∅ else tot c L X
  let f (T : Finset (Fin d)) (b : Fin k) := kappe (fach c E b) T
  have a : Abzug W L H r f (paargewicht r) := by
    refine ⟨fun X => ?_, ?_, fun _ _ _ => by unfold paargewicht; positivity, ?_⟩
    · unfold H
      split
      · exact empty_subset _
      · exact sdiff_subset
    · intro X Y rx xy _
      have := card_le_card xy
      unfold H
      split_ifs with h h' <;> first | exact empty_subset _ | omega | exact tot_mono xy
    · intro X _ rx b hb
      by_cases eq : X.card = r
      · have rp : (0:ℚ) < r.choose 2 := by exact_mod_cast Nat.choose_pos ir
        rw [show paargewicht r X.card = 5 by rw [eq]; unfold paargewicht; field_simp]
        apply expect_le (powersetCard_nonempty.mpr rx)
        intro T _
        unfold f kappe
        exact_mod_cast min_le_left 5 _
      · simp only [H, ite_eq_right eq] at hb
        apply (kappenmittel (c := c) sub ir rx b).trans
        rw [paargewicht, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast m.beste_le hb)
          (by unfold anteil; positivity)
  have half (X) (_ : X ⊆ W) (rx : r ≤ X.card) : 2 * (H X).card ≤ X.card := by
    have := m.verlust (S := X) (card_pos.mp (by omega))
    unfold H
    split
    · simp
    · omega
  apply a.paare ir rw'.le half
  · intro T ht
    simp [H, (mem_powersetCard.mp ht).2, f]
  · have eq : H W = tot c L W := ite_eq_right rw'.ne'
    rw [eq, add_comm]
    apply add_le_add
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (tot c L W).card ≤ W.card from by
          have := half W (Subset.refl _) rw'.le; rw [eq] at this; omega))
        (a.pos _ rw'.le le_rfl)
    · apply (sum_le_sum (s := L \ tot c L W) (fun b _ => kappenmittel (c := c) sub ir rw'.le b)).trans
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by unfold masse at arm; exact_mod_cast arm)
        (by unfold anteil; positivity)

end ZL
