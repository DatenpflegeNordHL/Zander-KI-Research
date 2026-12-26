/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.OldColors

/-! The spacing rule for two or three rows, and the last step on the remaining interval. The set X
itself serves as a lower witness for the hits of its color from level two on. -/
open Finset Reduction
namespace Gross.B
variable {n k : ℕ} {c : Cube n → Fin k} {X U V W : Cube n}
  {F A : Finset (Fin k)} {z : Fin k} {a i l : ℕ}

theorem tripel (free : ¬ Diamond c) (rx : Reihe c X W)
    (ru : Reihe c U W) (rv : Reihe c V W) (du : Disjoint U W)
    (xu : X ⊆ U) (uv : U ⊆ V) (ai : a < i) (il : i < l) (lm : l ≤ W.card)
    (ha : farbe c X W a = z) (hi : farbe c U W i = z) (hl : farbe c V W l = z) :
    Eng a i l := by
  obtain ⟨T, tw, ct⟩ := exists_subset_card_eq lm
  obtain ⟨I, it, ci⟩ := exists_subset_card_eq (show a ≤ T.card by omega)
  exact abstand free ru du it tw ci ct (union_subset_union xu (Subset.refl _))
    (union_subset_union uv (Subset.refl _)) ((rang rx (it.trans tw) ci).trans (ha.trans hi.symm))
    ((rang rv tw ct).trans (hl.trans hi.symm)) ai il

theorem paar (free : ¬ Diamond c) (ru : Reihe c U W) (rv : Reihe c V W)
    (du : Disjoint U W) (uv : U ⊆ V) (hi : farbe c U W i = z)
    (hl : farbe c V W l = z) (zeug : ∃ L ⊆ U, c L = z)
    (pi : 0 < i) (il : i < l) (lm : l ≤ W.card) : Eng 0 i l := by
  obtain ⟨T, tw, ct⟩ := exists_subset_card_eq lm
  obtain ⟨L, lu, cl⟩ := zeug
  exact abstand free ru du (empty_subset T) tw rfl ct (lu.trans subset_union_left)
    (union_subset_union uv (Subset.refl _)) (cl.trans hi.symm)
    ((rang rv tw ct).trans (hl.trans hi.symm)) pi il

theorem reihe_zahl (free : ¬ Diamond c) (s : Stand c X F A) (dw : Disjoint X W)
    (r : Reihe c X W) (b : Fin k) :
    last (farbe c X W) (W.card+1) b ≤ wert F A (c X) b := by
  let w := farbe c X W
  let N := W.card+1
  have n0 : w 0 = c X := null r
  have alle (p : ℕ) : w p ∈ F ∪ A :=
    s.alle _ subset_union_left
  have alt (h : b ∈ A ∨ b = c X) : (treffer w N b).card ≤ 2 := by
    have ze : ∃ L ⊆ X, c L = b := by
      rcases h with g|g
      · obtain ⟨L, lx, cl⟩ := s.zeuge b g
        exact ⟨L, lx.1, cl⟩
      · exact ⟨X, Subset.refl _, g.symm⟩
    apply zwei
    intro i hi l hl il
    obtain ⟨⟨pi, _⟩, ci⟩ := trifft.mp hi
    obtain ⟨⟨_, lm⟩, cl⟩ := trifft.mp hl
    exact paar free r r dw (Subset.refl _) ci cl ze (by omega) il (Nat.le_of_lt_succ lm)
  have vier : (treffer w N b).card ≤ 4 := by
    by_contra! h
    obtain ⟨a, ha, p, _, i, hi, q, _, l, hl, ap, pi, iq, ql⟩ := fuenf h
    obtain ⟨⟨_, lm⟩, cl⟩ := trifft.mp hl
    have e := (tripel free r r r dw (Subset.refl _) (Subset.refl _)
      (ap.trans pi) (iq.trans ql) (Nat.le_of_lt_succ lm)
      (trifft.mp ha).2 (trifft.mp hi).2 cl).2
    omega
  change (treffer w N b).card + punkt (w 0) 2 b ≤ _
  rw [n0]
  by_cases hb : b ∈ F ∪ A
  · have or := mem_union.mp hb
    by_cases h : b ∈ A ∨ b = c X
    · have h2 := alt h
      unfold wert grund punkt
      split_ifs <;> first | omega | grind
    · simp only [not_or] at h
      simp [wert, grund, punkt, h.1, h.2, or.resolve_right h.1, vier]
  · have emp : treffer w N b = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact hb ((trifft.mp hi).2 ▸ alle i)
    have ne : b ≠ c X := fun e => hb (e ▸ s.alle X (Subset.refl _))
    simp [emp, punkt, ne]

end Gross.B

namespace Gross
open B
/-- The price of the state pays for all remaining positions of a chain. -/
theorem abschluss : Abschluss := by
  intro n k c X F A free s r
  have h := (sum_last _ _).trans (sum_le_sum
    (fun b _ => reihe_zahl free s disjoint_compl_right r b))
  rw [sum_wert, card_compl, Fintype.card_fin] at h
  unfold preis4
  split_ifs at * <;> omega
end Gross
