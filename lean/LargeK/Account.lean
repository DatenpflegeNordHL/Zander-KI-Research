/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Ledger

/-! During the search, colors that could be removed stay in the ledger. At the chosen cut their price
is credited exactly once. -/
open Finset Reduction
namespace Gross.Halb
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {b : Fin k} {t p P : ℕ}
    {F A : Finset (Fin k)} {l : List Marke}

def Zahlung (c : Cube n → Fin k) (X W : Cube n) (P : ℕ) : Prop :=
  ∃ T ⊆ W, 0 < T.card ∧ T.card ≤ 12 ∧ ∃ F' A', Stand c (X ∪ T) F' A' ∧
    preis5 c (X ∪ T) F' A' + 2 * T.card ≤ P

/-- P is the initial price. The number p counts the units saved since then, including the old
surcharge at the start. -/
structure Konto (c : Cube n → Fin k) (X W : Cube n) (P t p : ℕ)
    (F A : Finset (Fin k)) (l : List Marke) : Prop where
  fremd : Disjoint F A
  alle : ∀ Y, X ⊆ Y → c Y ∈ F ∪ A
  buch : Buch c X W t A l
  summe : 8 * F.card + 5 * A.card + p = P

theorem start (h : Stand c X F A) :
    Konto c X W (preis5 c X F A) 0 (if c X ∈ A then 4 else 0) F A [] := by
  refine ⟨h.fremd, h.alle, .leer ?_, rfl⟩
  intro b hb I _ _
  obtain ⟨Z, hz, col⟩ := h.zeuge b hb
  exact ⟨Z, hz.1.trans subset_union_left, col⟩

/-- The first hit of a new color creates a mark and yields 8−5. -/
theorem Konto.neu (h : Konto c X W P t p F A l) (hit : Rang c X W b t) (hb : b ∈ F) :
    Konto c X W P (t+1) (p+3) (F.erase b) (insert b A) ((t,13) :: l) := by
  have ha := disjoint_left.mp h.fremd hb
  refine ⟨disjoint_insert_right.mpr ⟨notMem_erase _ _,
    disjoint_of_subset_left (erase_subset _ _) h.fremd⟩, ?_,
    .dazu ha (Nat.lt_succ_self t) hit.basis sperre_dreizehn h.buch.weiter, ?_⟩
  · intro Y hY
    by_cases eq : c Y = b
    · exact mem_union.mpr (.inr (mem_insert.mpr (.inl eq)))
    · exact mem_union.mpr ((mem_union.mp (h.alle Y hY)).imp
        (fun hf => mem_erase.mpr ⟨eq, hf⟩) (fun ha => mem_insert.mpr (.inr ha)))
  · have hf := card_insert_of_notMem (notMem_erase b F)
    rw [insert_erase hb] at hf
    rw [card_insert_of_notMem ha]
    have := h.summe
    omega

/-- The surcharge is computed cautiously from the old ledger. The colors that remain after the cut
form a subset of it. -/
theorem Konto.schnitt (h : Konto c X W P t p F A l) (dis : Disjoint X W)
    (pos : 0 < t) (klein : t ≤ 12) {T : Cube n} (sub : T ⊆ W) (ct : T.card = t)
    (geld : 2*t + (if c (X ∪ T) ∈ A then 4 else 0) ≤ p + ertrag t l) :
    Zahlung c X W P := by
  obtain ⟨B, ba, zahl, zeuge, alle⟩ := h.buch.bilanz dis pos klein sub ct
  refine ⟨T, sub, by omega, by omega, F, B,
    ⟨disjoint_of_subset_right ba h.fremd, ?_, zeuge⟩, ?_⟩
  · intro Y hY
    exact mem_union.mpr ((mem_union.mp (h.alle Y (subset_union_left.trans hY))).imp_right
      (alle Y hY))
  · have := h.summe
    unfold preis5
    by_cases hB : c (X ∪ T) ∈ B
    · rw [ite_eq_left hB]
      rw [ite_eq_left (ba hB)] at geld
      omega
    · rw [ite_eq_right hB]
      split at geld <;> omega

end Gross.Halb
