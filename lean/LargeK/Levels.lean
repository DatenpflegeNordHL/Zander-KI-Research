/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.SearchTree

/-! What a mark promises in the original coloring. -/
open Finset Reduction
namespace Gross.Halb
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {b : Fin k} {s t e : ℕ}

/-- After a hit on level t over a base on level s, the deadline guarantees six sets in every later
block of the given size. -/
theorem sechs {d : ℕ} (st : s < t) (hd : frist s t ≤ d) :
    t < d ∧ 6 ≤ (d - s).choose (t - s) := by
  unfold frist at hd
  rw [ite_eq_right (by omega : t ≠ s)] at hd
  split_ifs at hd with h1 h2
  · rw [show t - s = 1 by omega, Nat.choose_one_right]
    omega
  · refine ⟨by omega, ?_⟩
    have H := Nat.choose_le_choose (t-s) (show t-s+2 ≤ d-s by omega)
    apply le_trans _ H
    rcases (show t-s = 2 ∨ t-s = 3 ∨ t-s = 4 by omega) with h | h | h <;> rw [h] <;> decide
  · refine ⟨by omega, ?_⟩
    apply le_trans _ (Nat.choose_le_choose (t-s) (show t-s+1 ≤ d-s by omega))
    rw [← Nat.choose_symm (show t-s ≤ t-s+1 by omega),
        show t-s+1-(t-s) = 1 by omega, Nat.choose_one_right]
    omega

/-- A witness on or below every extension on level s. -/
def Basis (c : Cube n → Fin k) (X W : Cube n) (b : Fin k) (s : ℕ) : Prop :=
  ∀ I ⊆ W, I.card = s → ∃ Z ⊆ X ∪ I, c Z = b

/-- From e on, the color is forbidden in the whole upper interval. The proof needs this only up to
block size twelve. -/
def Sperre (c : Cube n → Fin k) (X W : Cube n) (b : Fin k) (e : ℕ) : Prop :=
  ∀ T ⊆ W, e ≤ T.card → T.card ≤ 12 → ∀ Y, X ∪ T ⊆ Y → c Y ≠ b

/-- The whole level t has color b. -/
def Rang (c : Cube n → Fin k) (X W : Cube n) (b : Fin k) (t : ℕ) : Prop :=
  ∀ I ⊆ W, I.card = t → c (X ∪ I) = b

theorem Rang.basis (h : Rang c X W b t) : Basis c X W b t :=
  fun I hI hi => ⟨X ∪ I, Subset.rfl, h I hI hi⟩

theorem sperre_dreizehn : Sperre c X W b 13 := by
  intro T _ h g
  omega

theorem Sperre.kombiniere {e' : ℕ} (h : Sperre c X W b e) (h' : Sperre c X W b e') :
    Sperre c X W b (min e e') := by
  rcases le_total e e' with he | he
  · rwa [min_eq_left he]
  · rwa [min_eq_right he]

theorem echt {I J : Cube n} (h : I ⊆ J) (lt : I.card < J.card) : I ⊂ J :=
  ⟨h, fun rev => (Nat.not_le_of_lt lt) (card_le_card rev)⟩

theorem block_echt {I T : Cube n} (dis : Disjoint X W) (sub : T ⊆ W) (hi : I ⊆ T)
    (lt : I.card < T.card) : X ∪ I ⊂ X ∪ T := by
  apply echt (union_subset_union_right hi)
  rw [card_union_of_disjoint (disjoint_of_subset_right (hi.trans sub) dis),
    card_union_of_disjoint (disjoint_of_subset_right sub dis)]
  omega

theorem Basis.zeuge {T : Cube n} (h : Basis c X W b s)
    (dis : Disjoint X W) (sub : T ⊆ W) (lt : s < T.card) :
    ∃ Z, Z ⊂ X ∪ T ∧ c Z = b := by
  obtain ⟨I, hi, ci⟩ := exists_subset_card_eq lt.le
  obtain ⟨Z, hz, cz⟩ := h I (hi.trans sub) ci
  exact ⟨Z, Finset.ssubset_of_subset_of_ssubset hz (block_echt dis sub hi (by omega)), cz⟩

/-- Six different subsets of the same size. -/
theorem auswahl {V : Cube n} {r : ℕ} (h : 6 ≤ V.card.choose r) :
    ∃ p : Fin 6 → Cube n, Function.Injective p ∧ ∀ i, p i ⊆ V ∧ (p i).card = r := by
  let D := powersetCard r V
  have hd : 6 ≤ D.card := by rwa [show D = powersetCard r V from rfl, card_powersetCard]
  let f := (equivFin D).symm
  refine ⟨fun i => (f (Fin.castLE hd i)).val, fun i j he => ?_,
    fun i => mem_powersetCard.mp (f (Fin.castLE hd i)).property⟩
  exact Fin.castLE_injective hd (f.injective (Subtype.ext he))

/-- The spacing rule, both for a new color and for one that is already old before X.
The top may be any superset of the later cut. -/
theorem sperren (free : ¬ Diamond c) (dis : Disjoint X W)
    (h : Basis c X W b s) (st : s < t) (hit : Rang c X W b t) :
    Sperre c X W b (frist s t) := by
  intro T sub hd _ Y hY col
  obtain ⟨td, h6⟩ := sechs st hd
  obtain ⟨I, hi, ci⟩ := exists_subset_card_eq (st.trans td).le
  obtain ⟨Z, hz, cz⟩ := h I (hi.trans sub) ci
  rw [← ci, ← card_sdiff_of_subset hi, ci] at h6
  obtain ⟨p, inj, hp⟩ := auswahl h6
  have pi (i) : Disjoint I (p i) := disjoint_of_subset_right (hp i).1 disjoint_sdiff
  have pt (i) : I ∪ p i ⊆ T := union_subset hi ((hp i).1.trans sdiff_subset)
  have size (i) : (I ∪ p i).card = t := by
    rw [card_union_of_disjoint (pi i), ci, (hp i).2]
    omega
  refine free ⟨Z, Y, fun i => X ∪ (I ∪ p i), cz.trans col.symm,
    fun i => (hit _ ((pt i).trans sub) (size i)).trans cz.symm, ?_, ?_⟩
  · intro i
    exact ⟨Finset.ssubset_of_subset_of_ssubset hz
      (block_echt dis ((pt i).trans sub) subset_union_left (by rw [ci, size]; omega)),
      Finset.ssubset_of_ssubset_of_subset (block_echt dis sub (pt i) (by rw [size]; omega)) hY⟩
  · intro i j ij he
    apply ij
    apply inj
    apply eq_of_subset_of_card_le _ (by rw [(hp i).2, (hp j).2])
    intro x hx
    have hx' := mem_sdiff.mp ((hp i).1 hx)
    have hy := he (mem_union.mpr (Or.inr (mem_union.mpr (Or.inr hx))))
    exact (mem_union.mp ((mem_union.mp hy).resolve_left
      (disjoint_right.mp dis (sub hx'.1)))).resolve_left hx'.2

end Gross.Halb
