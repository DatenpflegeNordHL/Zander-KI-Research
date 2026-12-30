/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Ohne

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem Dicht.eng (h : Dicht f E a) : Eng f a univ := by
  intro X _ x
  by_contra! no
  obtain ⟨Y,s,y⟩ := exists_subset_card_eq x
  have v : Frei f a Y := fun Q u => no Q (u.trans s)
  let V := Yᶜ.filter fun i => (nach f Y a i).card ≤ 3
  have vs : V ⊆ Yᶜ := filter_subset _ _
  have vc : V.card ≤ 2 := by
    by_contra! l
    obtain ⟨T,t,z⟩ := exists_subset_card_eq (show 3 ≤ V.card by omega)
    have d : Disjoint Y T := Disjoint.mono_right (t.trans vs) disjoint_compl_right
    have low := h.dreizehn (X := Y ∪ T) (by rw [card_union_of_disjoint d,y,z])
    rw [anz_union f a d,anz_null.mpr v] at low
    have p : anz f T a ≤ (T.powersetCard 2).card := card_filter_le _ _
    rw [card_powersetCard,z,show Nat.choose 3 2 = 3 by decide] at p
    have g := sum_le_sum (s := T) (f := fun i => (nach f Y a i).card)
      (g := fun _ => 3) (fun i m => (mem_filter.mp (t m)).2)
    rw [sum_const,smul_eq_mul,z] at g
    omega
  have l : 14 ≤ (Yᶜ \ V).card := by
    rw [card_sdiff_of_subset vs,card_compl,y,show Fintype.card Punkt = 21 by simp [Punkt]]
    omega
  obtain ⟨L,u,k⟩ := exists_subset_card_eq l
  obtain ⟨S,b,e,r⟩ := h.vier (h.aussen_eng y v) (u.trans sdiff_subset) k
  have cross (i) (m : i ∈ S) : Y.card ≤ (nach f Y a i).card + 1 := by
    obtain ⟨n,w⟩ := mem_sdiff.mp (u (b m))
    by_contra! t
    exact w (mem_filter.mpr ⟨n,by omega⟩)
  obtain ⟨T,t,z,q⟩ := gemeinsam cross
  obtain ⟨j,o⟩ := card_pos.mp (show 0 < T.card by omega)
  have n : j ∉ S := fun p => mem_compl.mp (mem_sdiff.mp (u (b p))).1 (t o)
  apply kein_fuenf h.feld (a := a) (Y := insert j S) (by rw [card_insert_of_notMem n,e])
  apply rein_insert r
  intro i m
  rw [pair_comm]
  exact (mem_nach.mp (q i m o)).2
