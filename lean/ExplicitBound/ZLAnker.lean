/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLPreisFolge
import ExplicitBound.ZLFenster

open Finset
open scoped BigOperators
namespace ZL
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L R : Finset (Fin k)}
  {X W : Finset (Fin d)} {b : Fin k}

def trefferwert (c : Finset (Fin d) → Fin k) (b : Fin k) (X : Finset (Fin d)) : ℚ :=
  if c X = b then anteilRang X.card else 0

def zaehlt (c : Finset (Fin d) → Fin k) (R : Finset (Fin k)) (X : Finset (Fin d)) : ℚ :=
  if c X ∈ R then anteilRang X.card else 0

theorem treffer_le (c : Finset (Fin d) → Fin k) (b : Fin k) (X : Finset (Fin d)) :
    trefferwert c b X ≤ punkt c b X := by
  unfold trefferwert punkt
  split
  · exact anteil_eins _
  · exact le_rfl

theorem gang_treffer (W : Finset (Fin d)) (c : Finset (Fin d) → Fin k) (R : Finset (Fin k)) :
    gang W (zaehlt c R) = ∑ b ∈ R, gang W (trefferwert c b) := by
  have eq (X : Finset (Fin d)) : zaehlt c R X = ∑ b ∈ R, trefferwert c b X := by
    simp [zaehlt, trefferwert]
  unfold gang
  rw [sum_comm (s := R)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [eq]
  rw [expect_sum_comm]

theorem gang_zerlegt (W : Finset (Fin d)) (c : Finset (Fin d) → Fin k) (P L : Finset (Fin k))
    (sub : L ⊆ P) : gang W (zaehlt c P) = gang W (zaehlt c (P \ L)) + gang W (zaehlt c L) := by
  rw [gang_treffer, gang_treffer, gang_treffer, sum_sdiff sub]

theorem gang_deckt (deck : ∀ X ⊆ W, c X ∈ P) :
    (W.card:ℚ) - 18 ≤ gang W (zaehlt c P) := by
  have eq : gang W (zaehlt c P) = ∑ i ∈ range (W.card+1), anteilRang i := by
    refine sum_congr rfl fun i hi => ?_
    have le : i ≤ W.card := by have := mem_range.mp hi; omega
    rw [← expect_const (powersetCard_nonempty.mpr le) (anteilRang i)]
    refine expect_congr rfl fun X hx => ?_
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hx
    rw [zaehlt, ite_eq_left (deck _ sub), eq]
  rw [eq]
  have z := rang_verlust (W.card+1)
  push_cast at z
  linarith

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem anker (W : Finset (Fin d)) (hl : b ∈ L) :
    gang W (trefferwert c b) ≤ 21/20 := by
  apply gang_letzter _ _ (by norm_num)
  intro X _ hit
  have h : c X = b := by by_contra e; simp [trefferwert,e] at hit
  have lebt : b ∉ tot c L X := fun e => (mem_tot.mp e).2 X (Subset.refl _) h
  apply rangfolge
  · intro i ii _
    exact expect_eq_zero fun T ht => by
      unfold trefferwert
      rw [(mem_powersetCard.mp ht).2, anteil_frueh ii, ite_self]
  · rw [powersetCard_self, expect_singleton, trefferwert, ite_eq_left h]
  · intro i _
    apply (expect_le_expect (s := X.powersetCard i) (fun T _ => treffer_le c b T)).trans
    unfold punkt
    rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    apply m.breite hl lebt
    · exact fun _ ht => ⟨(mem_filter.mp ht).2, (mem_powersetCard.mp (mem_filter.mp ht).1).1⟩
    · intro U hu T ht ut
      have := (mem_powersetCard.mp (mem_filter.mp ht).1).2
      have := (mem_powersetCard.mp (mem_filter.mp hu).1).2
      exact eq_of_subset_of_card_le ut (by omega)

theorem freie (W : Finset (Fin d)) (R : Finset (Fin k)) :
    gang W (zaehlt c R) ≤ 5 * R.card := by
  rw [gang_treffer, mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro b _
  apply le_trans _ (m.fenster W b)
  exact sum_le_sum fun _ _ => expect_le_expect fun T _ => treffer_le c b T

theorem alte (W : Finset (Fin d)) (sub : R ⊆ L) :
    gang W (zaehlt c R) ≤ 21/20 * R.card := by
  rw [gang_treffer, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ h => m.anker W (sub h)

theorem untergrenze : 25 * B + 29 * L.card ≤ 5 * d + 360 := by
  have h := gang_deckt (W := univ) (P := P) (c := c) fun X _ => m.ganz.farben X trivial
  rw [gang_zerlegt _ _ _ _ m.ganz.teilL, card_univ, Fintype.card_fin] at h
  have e := h.trans (add_le_add (m.freie _ _) (m.alte _ (Subset.refl _)))
  rw [card_sdiff_of_subset m.ganz.teilL, Nat.cast_sub (card_le_card m.ganz.teilL)] at e
  have g : 4*(P.card:ℚ) + B ≤ d + 2*(L.card:ℚ) := by exact_mod_cast m.gross
  have v : 25*(B:ℚ) + 29*(L.card:ℚ) ≤ 5*(d:ℚ) + 360 := by linarith
  have t : 25*B+29*L.card ≤ 5*d+360 := by exact_mod_cast v
  omega

end Minimal
end ZL
