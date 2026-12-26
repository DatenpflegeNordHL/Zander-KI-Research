/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Setup

/-! Storing new colors as old ones from extensions of different colors. -/

open Finset Reduction Stack
namespace Gross
variable {n k : ℕ} {β : Type}

/-- One of the two cases on a level. -/
def Rangtest (g : Cube n → β) (S : Cube n) (i : ℕ) : Prop :=
  (∀ I J, I ⊆ S → J ⊆ S → I.card = i → J.card = i → g I = g J) ∨
  ∃ T ⊆ S, T.card = i - 1 ∧
    ∀ x ∈ S \ T, ∀ y ∈ S \ T, g (insert x T) = g (insert y T) → x = y

/-- Selection with a given threshold. -/
def AuswahlAb (r b L : ℕ) : Prop :=
  ∀ (n : ℕ) (β : Type) (g₁ g₂ : Cube n → β) (V : Cube n), L ≤ V.card →
    ∃ S ⊆ V, S.card = b ∧ ∀ g, (g = g₁ ∨ g = g₂) → ∀ i, 1 ≤ i → i ≤ r → Rangtest g S i

def Gleich (g : Cube n → β) (S : Cube n) (r : ℕ) : Prop :=
  ∀ I J, I ⊆ S → J ⊆ S → I.card = J.card → I.card ≤ r → g I = g J

def Bunt (g : Cube n → β) (S : Cube n) (r : ℕ) : Prop :=
  ∃ T ⊆ S, T.card < r ∧
    ∀ x ∈ S \ T, ∀ y ∈ S \ T, g (insert x T) = g (insert y T) → x = y

theorem alternative {g : Cube n → β} {S : Cube n} {r : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ r → Rangtest g S i) :
    Gleich g S r ∨ Bunt g S r := by
  by_cases hb : Bunt g S r
  · exact Or.inr hb
  left
  intro I J hI hJ eq le
  by_cases h0 : I.card = 0
  · rw [card_eq_zero.mp h0, card_eq_zero.mp (eq.symm.trans h0)]
  rcases h I.card (by omega) le with same | ⟨T, sub, ct, diff⟩
  · exact same I J hI hJ rfl eq.symm
  · exact (hb ⟨T, sub, by omega, diff⟩).elim

variable {c : Cube n → Fin k} {X Y S : Cube n} {F A : Finset (Fin k)}

/-- Turn exactly D new colors into old ones. -/
theorem speichere (s : Stand c X F A) (xy : X ⊆ Y)
    {D : Finset (Fin k)} (df : D ⊆ F)
    (w : ∀ b ∈ D, ∃ Z, Z ⊂ Y ∧ c Z = b) :
    Stand c Y (F \ D) (A ∪ D) ∧ (F \ D).card + D.card = F.card ∧
      (A ∪ D).card = A.card + D.card := by
  refine ⟨⟨?_, ?_, ?_⟩, card_sdiff_add_card_eq_card df,
    card_union_of_disjoint (disjoint_of_subset_right df s.fremd.symm)⟩
  · refine disjoint_left.mpr fun b hb he => ?_
    obtain ⟨hf, hd⟩ := mem_sdiff.mp hb
    exact hd ((mem_union.mp he).resolve_left (disjoint_left.mp s.fremd hf))
  · intro Z hZ
    rcases mem_union.mp (s.alle Z (xy.trans hZ)) with hf | ha
    · by_cases hd : c Z ∈ D
      · exact mem_union_right _ (mem_union_right _ hd)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hf, hd⟩)
    · exact mem_union_right _ (mem_union_left _ ha)
  · intro b hb
    rcases mem_union.mp hb with ha | hd
    · obtain ⟨Z, sub, eq⟩ := s.zeuge b ha
      exact ⟨Z, sub.trans_subset xy, eq⟩
    · exact w b hd

/-- In the row over Y, which is X or X with h, we find t new colors. Two different extensions ensure
that all witnesses are proper subsets. -/
theorem sammle {r t : ℕ} (s : Stand c X F A) (xy : X ⊆ Y) (dis : Disjoint Y S)
    (ht : 2 ≤ t) (size : A.card + (r - 1) + t ≤ S.card)
    (hb : Bunt (fun I => c (Y ∪ I)) S r) :
    ∃ W ⊆ S, 0 < W.card ∧ W.card ≤ r - 1 + t ∧
      ∃ D ⊆ F, D.card = t ∧ ∀ b ∈ D, ∃ Z, Z ⊂ Y ∪ W ∧ c Z = b := by
  obtain ⟨T, ts, tr, inj⟩ := hb
  let f := fun x => c (Y ∪ insert x T)
  have old : ((S \ T).filter fun x => f x ∈ A).card ≤ A.card := by
    refine card_le_card_of_injOn f (fun x hx => (mem_filter.mp hx).2) ?_
    exact fun x hx y hy => inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have count := card_filter_add_card_filter_not (s := S \ T) (fun x => f x ∈ A)
  have total := card_sdiff_add_card_eq_card ts
  obtain ⟨U, hu, cu⟩ := exists_subset_card_eq
    (show t ≤ ((S \ T).filter fun x => f x ∉ A).card from by omega)
  have us : U ⊆ S \ T := fun _ h => (mem_filter.mp (hu h)).1
  have sub : T ∪ U ⊆ S := union_subset ts (us.trans sdiff_subset)
  have add : (T ∪ U).card = T.card + U.card :=
    card_union_of_disjoint (disjoint_right.mpr fun _ h => (mem_sdiff.mp (us h)).2)
  refine ⟨T ∪ U, sub, by omega, by omega, U.image f, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact (mem_union.mp (s.alle _ (xy.trans (subset_union_left (s₂ := insert x T))))).resolve_right
      (mem_filter.mp (hu hx)).2
  · exact (card_image_iff.mpr (fun x hx y hy => inj x (us hx) y (us hy))).trans cu
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    refine ⟨Y ∪ insert x T, ⟨union_subset_union (Subset.refl _)
      (insert_subset (mem_union_right _ hx) subset_union_left), ?_⟩, rfl⟩
    intro rev
    have le := (card_le_card rev).trans (card_union_le _ _)
    rw [card_union_of_disjoint (disjoint_of_subset_right sub dis)] at le
    have := card_insert_le x T
    omega

end Gross
