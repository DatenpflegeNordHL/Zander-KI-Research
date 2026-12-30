/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Rund
import TenColors.L21Paare

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem schnitt_klein (v : Frei f a Y) (r : Rein f a S) : (S ∩ Y).card ≤ 1 := by
  by_contra! h
  obtain ⟨Q,s,q⟩ := exists_subset_card_eq (show 2 ≤ (S ∩ Y).card by omega)
  exact v Q (s.trans inter_subset_right) q (r Q (s.trans inter_subset_left) q)

theorem Dicht.aussen_eng (h : Dicht f E a) (y : Y.card = 5) (v : Frei f a Y) : Eng f a Yᶜ := by
  intro X s x
  by_contra! w
  have d : Disjoint Y X := Disjoint.mono_right s disjoint_compl_right
  obtain ⟨S,u,k,r⟩ := h.drei (X := Y ∪ X) (by rw [card_union_of_disjoint d];omega)
  have z : S ⊆ S ∩ Y ∪ S ∩ X := by
    intro i m
    rcases mem_union.mp (u m) with l|l
    · exact mem_union_left _ (mem_inter.mpr ⟨m,l⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨m,l⟩)
  have := (card_le_card z).trans (card_union_le _ _)
  have := schnitt_klein v r
  have := schnitt_klein (show Frei f a X from w) r
  omega

theorem Dicht.dreizehn (h : Dicht f E a) (x : X.card = 8) : 13 ≤ anz f X a := by
  obtain ⟨T,s,t,g⟩ := erweitere h.feld x.le
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (T \ X).card by rw [card_sdiff_of_subset s,t,x];decide)
  obtain ⟨u,n⟩ := mem_sdiff.mp m
  have e := eq_of_subset_of_card_le (insert_subset u s) (by rw [card_insert_of_notMem n,t,x])
  have l := h.gut _ t g
  rw [← e,plus_grad f a n] at l
  have := card_le_card (nach_sub f X a i)
  omega
