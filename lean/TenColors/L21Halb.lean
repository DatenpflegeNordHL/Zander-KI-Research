/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Pfad

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {c : Fin 3} {X Y S T U Q : Stelle21} {i j : Punkt}

theorem halb (u : OhneDrei f c X) (p : (schwer f c X).card ≤ 4) (k : ℕ) (x : 2*k ≤ X.card + 1) :
    ∃ T ⊆ X, T.card = k ∧ Frei f c T := by
  induction k generalizing X with
  | zero =>
    exact ⟨∅,empty_subset _,card_empty,fun Q s q => by
      rw [subset_empty.mp s,card_empty] at q;omega⟩
  | succ k ih =>
    have klein (Y : Stelle21) (s : Y ⊆ X) (a : X.card ≤ Y.card + 2) :
        ∃ T ⊆ Y, T.card = k ∧ Frei f c T :=
      ih (fun S b => u S (b.trans s)) ((card_le_card (schwer_mono f c s)).trans p) (by omega)
    by_cases mal : ∃ i ∈ X, (nach f X c i).card ≤ 1
    · obtain ⟨i,m,g⟩ := mal
      let V := X \ insert i (nach f X c i)
      have vs : V ⊆ X := sdiff_subset
      obtain ⟨T,s,e,v⟩ := klein V vs (by
        have := card_sdiff_add_card_inter X (insert i (nach f X c i))
        have := (card_le_card (inter_subset_right (s₁ := X) (s₂ := insert i (nach f X c i)))).trans
          (card_insert_le _ _)
        unfold V
        omega)
      have it : i ∉ T := fun h => (mem_sdiff.mp (s h)).2 (mem_insert_self _ _)
      have d : Disjoint T (nach f X c i) :=
        disjoint_left.mpr fun _ j n => (mem_sdiff.mp (s j)).2 (mem_insert_of_mem n)
      exact ⟨insert i T,insert_subset m (s.trans vs),by rw [card_insert_of_notMem it,e],
        frei_add v (s.trans vs) d⟩
    push Not at mal
    by_contra no
    let P := (X.powersetCard 2).filter (fun Q => f Q = some c)
    have pf (Q) (m : Q ∈ P) :
        ∃ S ∈ schwer f c X, mitte f c S = Q ∧ ∃ j ∈ S, (nach f S c j).card ≤ 1 := by
      obtain ⟨w,z⟩ := mem_filter.mp m
      obtain ⟨s,q⟩ := mem_powersetCard.mp w
      obtain ⟨T,t,l,v⟩ := klein (X \ Q) sdiff_subset (by rw [card_sdiff_of_subset s,q];omega)
      have tx : T ⊆ X := t.trans sdiff_subset
      have d : Disjoint T Q := disjoint_left.mpr fun _ a => (mem_sdiff.mp (t a)).2
      refine pfad_mitte u s q z tx d v ?_
      intro i b
      by_contra h
      have dis : Disjoint T (nach f X c i) :=
        disjoint_left.mpr fun j a n => h ⟨j,a,n⟩
      exact no ⟨insert i T,insert_subset (s b) tx,
        by rw [card_insert_of_notMem (disjoint_right.mp d b),l],frei_add v tx dis⟩
    have le : P ⊆ (schwer f c X).image (mitte f c) := by
      intro Q z
      obtain ⟨S,m,q,_⟩ := pf Q z
      exact mem_image.mpr ⟨S,m,q⟩
    have size : anz f X c ≤ 4 := (card_le_card le).trans (card_image_le.trans p)
    have sum := sum_le_sum (s := X) (f := fun _ => 2) (g := fun j => Neuner.grad f X c j)
      (fun j m => by rw [grad_nach f c m];exact mal j m)
    rw [sum_const,smul_eq_mul,grad_summe] at sum
    obtain ⟨Q,q⟩ := card_pos.mp (by change 0 < anz f X c;omega : 0 < P.card)
    obtain ⟨S,m,_,j,a,b⟩ := pf Q q
    obtain ⟨⟨t,l⟩,_⟩ := mem_schwer.mp m
    have eq := eq_of_subset_of_card_le t (by omega)
    subst S
    exact (not_lt_of_ge b) (mal _ a)
