/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Grad

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
variable {f : Bild21} {a : Fin 3} {X Y S : Stelle21} {i j : Punkt}

theorem blatt (u : ∀ S ⊆ X, S.card ≤ 4 → anz f S a ≤ 2) (x : 0 < X.card) :
    ∃ i ∈ X, (nach f X a i).card ≤ 1 := by
  by_contra! h
  obtain ⟨i,m⟩ := card_pos.mp x
  obtain ⟨T,t,v⟩ := exists_subset_card_eq (show 2 ≤ (nach f X a i).card from h i m)
  obtain ⟨j,b⟩ := card_pos.mp (by omega : 0 < T.card)
  have ja := (mem_nach.mp (t b)).1
  obtain ⟨k,w⟩ := card_pos.mp (show 0 < ((nach f X a j).erase i).card by
    have := h j ja.2
    by_cases im : i ∈ nach f X a j
    · rw [card_erase_of_mem im];omega
    rw [erase_eq_of_notMem im];omega)
  obtain ⟨ki,kw⟩ := mem_erase.mp w
  obtain ⟨⟨kj,kx⟩,fg⟩ := mem_nach.mp kw
  let U := insert i (insert k T)
  have mU : i ∈ U := mem_insert_self _ _
  have small := u U (insert_subset m (insert_subset kx (t.trans (nach_sub _ _ _ _))))
    (by have := card_insert_le k T;have := card_insert_le i (insert k T);unfold U;omega)
  have tn : T ⊆ nach f U a i := by
    intro l d
    obtain ⟨⟨li,_⟩,c⟩ := mem_nach.mp (t d)
    exact mem_nach.mpr ⟨⟨li,mem_insert_of_mem (mem_insert_of_mem d)⟩,c⟩
  have p : 0 < anz f (U.erase i) a := by
    have jk : ({j,k} : Stelle21) ⊆ U.erase i := insert_subset
      (mem_erase.mpr ⟨ja.1,mem_insert_of_mem (mem_insert_of_mem b)⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨ki,mem_insert_of_mem (mem_insert_self _ _)⟩))
    exact card_pos.mpr ⟨{j,k},mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨jk,card_pair_eq_two_iff.mpr kj.symm⟩,fg⟩⟩
  rw [anz_ohne U a i,grad_nach f a mU] at small
  have := card_le_card tn
  omega

theorem frei_add (v : Frei f a Y) (t : Y ⊆ X) (w : Disjoint Y (nach f X a i)) :
    Frei f a (insert i Y) := by
  intro Q s q e
  by_cases m : i ∈ Q
  · obtain ⟨j,b⟩ := card_eq_one.mp (show (Q.erase i).card = 1 by rw [card_erase_of_mem m,q])
    have u := mem_erase.mp (show j ∈ Q.erase i by rw [b];simp)
    have jn := (mem_insert.mp (s u.2)).resolve_left u.1
    rw [← insert_erase m,b] at e
    exact disjoint_left.mp w jn (mem_nach.mpr ⟨⟨u.1,t jn⟩,e⟩)
  exact v Q (fun j n => (mem_insert.mp (s n)).resolve_left (fun g => m (g ▸ n))) q e

theorem wald (u : ∀ S ⊆ X, S.card ≤ 4 → anz f S a ≤ 2)
    (k : ℕ) (x : 2*k ≤ X.card + 1) : ∃ T ⊆ X, T.card = k ∧ Frei f a T := by
  induction k generalizing X with
  | zero =>
    exact ⟨∅,empty_subset _,card_empty,fun Q s q => by
      rw [subset_empty.mp s,card_empty] at q;omega⟩
  | succ k ih =>
    obtain ⟨i,m,g⟩ := blatt u (by omega)
    let V := X \ insert i (nach f X a i)
    have vs : V ⊆ X := sdiff_subset
    have p : 2*k ≤ V.card + 1 := by
      have := card_sdiff_add_card_inter X (insert i (nach f X a i))
      have := (card_le_card (inter_subset_right (s₁ := X) (s₂ := insert i (nach f X a i)))).trans
        (card_insert_le _ _)
      unfold V
      omega
    obtain ⟨T,s,e,v⟩ := ih (fun S b => u S (b.trans vs)) p
    have it : i ∉ T := fun h => (mem_sdiff.mp (s h)).2 (mem_insert_self _ _)
    have d : Disjoint T (nach f X a i) :=
      disjoint_left.mpr fun _ j n => (mem_sdiff.mp (s j)).2 (mem_insert_of_mem n)
    exact ⟨insert i T,insert_subset m (s.trans vs),by rw [card_insert_of_notMem it,e],
      frei_add v (s.trans vs) d⟩

end
end Kern.ZN.L21
