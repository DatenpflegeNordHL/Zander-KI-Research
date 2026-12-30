/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Halb

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem zwei_von_drei (s : S.card = 4) (k : 3 ≤ anz f S c) :
    ∃ T ⊆ S, T.card = 3 ∧ 2 ≤ anz f T c := by
  obtain ⟨i,m,g⟩ := nach_gross (f := f) (X := S) (a := c) (k := 1) (by omega)
  obtain ⟨Q,p,q⟩ := exists_subset_card_eq (show 2 ≤ (nach f S c i).card by omega)
  have n : i ∉ Q := fun u => selbst _ _ _ _ (p u)
  refine ⟨insert i Q,insert_subset m (p.trans (nach_sub _ _ _ _)),
    by rw [card_insert_of_notMem n,q],?_⟩
  have v : Q ⊆ nach f Q c i := by
    intro j u
    obtain ⟨⟨ne,_⟩,e⟩ := mem_nach.mp (p u)
    exact mem_nach.mpr ⟨⟨ne,u⟩,e⟩
  rw [plus_grad f c n]
  have := card_le_card v
  omega

theorem schwer_vier (h : Feld f E) (d : Disjoint Y X)
    (exc : ∀ S ∈ schwer f c X, Y ∪ S ∈ E)
    (m : i ∈ X) (v : (schwer f c (X.erase i)).Nonempty → ∃ D ∈ E, i ∈ D) :
    (schwer f c (X.erase i)).card ≤ 4 := by
  by_cases ne : (schwer f c (X.erase i)).Nonempty
  · obtain ⟨D,u,p⟩ := v ne
    let V := schwer f c (X.erase i)
    have vs : ∀ S ∈ V, S ⊆ X.erase i := fun _ q => (mem_schwer.mp q).1.1
    have low : V.image (Y ∪ ·) ⊆ E.erase D := by
      refine image_subset_iff.mpr fun S q => mem_erase.mpr ⟨?_,exc S (schwer_mono _ _ (erase_subset _ _) q)⟩
      intro e
      have g : i ∈ Y ∪ S := e.symm ▸ p
      exact notMem_erase i X (vs S q ((mem_union.mp g).resolve_left (disjoint_right.mp d m)))
    have z := card_le_card low
    have inj : Set.InjOn (Y ∪ ·) (↑V : Set Stelle21) := fun _ l _ r e =>
      union_inj (d.mono_right (erase_subset i X)) (vs _ l) (vs _ r) e
    rw [card_image_of_injOn inj,card_erase_of_mem u] at z
    exact z.trans (by have := h.few; omega)
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  omega

theorem drei_frei (y : Y.card = 5) (k : anz f Y c = 3) :
    ∃ T ⊆ Y, 3 ≤ T.card ∧ Frei f c T := by
  obtain ⟨i,m,g⟩ := nach_gross (f := f) (X := Y) (a := c) (k := 1) (by omega)
  rw [anz_ohne Y c i,grad_nach f c m] at k
  obtain ⟨T,t,u,v⟩ := weg f (Y.erase i) c
  rw [card_erase_of_mem m] at u
  exact ⟨T,t.trans (erase_subset _ _),by omega,v⟩
