/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-! Extremal colorings and the loss of a set (Section 2 of the article). -/

open Finset Reduction Stack
namespace Abstand
variable {r k : ℕ}

/-- Extremal coloring: no monochromatic induced D₆, and 2 · loss(A) < |A| for every
nonempty A. -/
structure Extremal (c : Cube r → Fin k) : Prop where
  free : ¬ Diamond c
  strict : ∀ A : Cube r, A.Nonempty → 2 * CutPrice.loss c A < A.card

/-- The colors of the i-subsets of X. -/
def farben (c : Cube r → Fin k) (i : ℕ) (X : Cube r) : Finset (Fin k) :=
  (X.powersetCard i).image c

/-- The first l positions. -/
def pos (r l : ℕ) : Cube r := univ.filter fun x => x.val < l

/-- The points at the positions E in the order σ. -/
def bild (σ : Equiv.Perm (Fin r)) (E : Cube r) : Cube r := E.map σ.toEmbedding

/-- Section 3: averaged over all orders, the i-subsets of the first t points carry
at most 6t colors. -/
def Sparsam (c : Cube r → Fin k) : Prop :=
  ∀ i t : ℕ, 2 ≤ i → i ≤ t → t < r →
    ∑ σ : Equiv.Perm (Fin r), (farben c i (bild σ (pos r t))).card ≤ 6 * t * r.factorial

/-- Section 4: M points w, a selected position for every edge with two to seven positions,
and for every position five new points. Exchanging the selected position of an edge for
one of its new points keeps the color of the edge. -/
def Auswahl (c : Cube r → Fin k) (M : ℕ) : Prop :=
  ∃ (w : Fin M ↪ Fin r) (stelle : Cube M → Fin M) (ersatz : Fin M → Fin 5 ↪ Fin r),
    (∀ p j q, ersatz p j ≠ w q) ∧
    ∀ E : Cube M, 2 ≤ E.card → E.card ≤ 7 → stelle E ∈ E ∧
      ∀ j, c (insert (ersatz (stelle E) j) ((E.erase (stelle E)).map w)) = c (E.map w)

/-- The color b has six different hits of one fixed rank inside A. -/
def Sechs (c : Cube r → Fin k) (A : Cube r) (b : Fin k) : Prop :=
  ∃ i, 6 ≤ ((A.powersetCard i).filter fun x => c x = b).card

/-- Six hits of equal rank inside z form a fork below z if z itself has that color. -/
theorem gabel {c : Cube r → Fin k} {z : Cube r} {b : Fin k} (s : Sechs c z b)
    (hz : c z = b) : ForkAt c b := by
  classical
  obtain ⟨i, hi⟩ := s
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hi
  let e : Fin 6 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  have h (j) : (e j).val ⊆ z ∧ (e j).val.card = i ∧ c (e j).val = b := by
    have := mem_filter.mp (hT (e j).property)
    exact ⟨(mem_powersetCard.mp this.1).1, (mem_powersetCard.mp this.1).2, this.2⟩
  have anti : ∀ a b, a ≠ b → ¬ (e a).val ⊆ (e b).val := by
    intro a b ab sub
    exact ab (e.injective (Subtype.ext (eq_of_subset_of_card_le sub
      (by rw [(h a).2.1, (h b).2.1]))))
  refine ⟨z, hz, fun j => (e j).val, fun j => ⟨(h j).2.2, (h j).1, fun rev => ?_⟩, anti⟩
  obtain ⟨m, hm⟩ := exists_ne j
  exact anti m j hm ((h m).1.trans rev)

theorem Sechs.mono {c : Cube r → Fin k} {A z : Cube r} {b : Fin k} (s : Sechs c A b)
    (sub : A ⊆ z) : Sechs c z b := by
  obtain ⟨i, hi⟩ := s
  exact ⟨i, hi.trans (card_le_card (filter_subset_filter _ (powersetCard_mono sub)))⟩

/-- Every color with six hits of equal rank inside A costs at least one unit. -/
theorem sechsVerlust (c : Cube r → Fin k) (A : Cube r) (T : Finset (Fin k))
    (h : ∀ b ∈ T, Sechs c A b) : T.card ≤ CutPrice.loss c A := by
  classical
  have sub : T ⊆ CutPrice.missing c A ∪ CutPrice.paid c A := by
    intro b hb
    have s := h b hb
    obtain ⟨i, hi⟩ := s
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < _ from lt_of_lt_of_le (by decide) hi)
    obtain ⟨hx, hc⟩ := mem_filter.mp hx
    have hx := (mem_powersetCard.mp hx).1
    by_cases f : ForkAt c b
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, f⟩, x, hx, hc⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨CutPrice.memUsed.mpr ⟨x, hc⟩, ?_⟩)
      rintro ⟨y, hy, e⟩
      exact f (gabel ((h b hb).mono hy) e)
  exact (card_le_card sub).trans (card_union_le _ _)

/-- Consequence used in the local arguments of Sections 5 and 6. -/
theorem Extremal.sechs {c : Cube r → Fin k} (E : Extremal c) (A : Cube r) (ne : A.Nonempty)
    (T : Finset (Fin k)) (h : ∀ b ∈ T, Sechs c A b) : 2 * T.card < A.card :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 2 (sechsVerlust c A T h)) (E.strict A ne)

/-- Reordering does not change the sum over all orders. This replaces all conditioning. -/
theorem umordnen {β ι : Type*} [AddCommMonoid β] (T : Finset ι)
    (τ : ι → Equiv.Perm (Fin r)) (f : Equiv.Perm (Fin r) → β) :
    ∑ σ, ∑ j ∈ T, f (σ * τ j) = T.card • ∑ σ, f σ := by
  rw [sum_comm, ← sum_const]
  exact sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.mulRight (τ j)) f

end Abstand
