/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Drei

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem Rahmen.loeschen (r : Rahmen f E a b c) (y : Y.card = 5) (h : anz f Y a = 1)
    (g : anz f Y b = 7) (w : Schwach f a b Y X) :
    ∃ T ⊆ Y, T.card = 2 ∧ ∀ j ∈ T, ∀ i ∈ X, f (Y.erase j ∪ X.erase i) = some c := by
  have info := fun i m => r.grad_drei y h g w (i := i) m
  have links (i) (m : i ∈ X) : Y.card ≤ (nach f Y a i).card + 1 := by
    have := (info i m).1
    have := w.deck i m
    omega
  obtain ⟨V,s,v,l⟩ := gemeinsam links
  have x := w.drei
  obtain ⟨T,t,tc⟩ := exists_subset_card_eq (show 2 ≤ V.card by omega)
  refine ⟨T,t.trans s,tc,?_⟩
  intro j u i m
  have z := s (t u)
  have no (k) (q : k ∈ X) : f {k,j} ≠ some b := by
    rw [(mem_nach.mp (l k q (t u))).2]
    exact fun e => r.ab (Option.some.inj e)
  have n := disjoint_right.mp w.dis m
  have ne : i ≠ j := fun e => n (e.symm ▸ z)
  have p := (info i m).2 j z
  rw [grad_gleich (mem_insert_of_mem z) ne.symm (by rw [pair_comm];exact no i m),
    erase_insert n] at p
  have b4 := anz_ohne (f := f) Y b j
  have la (k) (q : k ∈ X.erase i) : 3 ≤ (nach f (Y.erase j) a k).card := by
    have e : (nach f Y a k).erase j ⊆ nach f (Y.erase j) a k := by
      intro o o1
      simp only [mem_erase,mem_nach] at o1 ⊢
      tauto
    have t1 := card_le_card e
    have q1 := (mem_erase.mp q).2
    rw [card_erase_of_mem (l k q1 (t u))] at t1
    have := links k q1
    omega
  have lb (k) (q : k ∈ X.erase i) : 1 ≤ (nach f (Y.erase j) b k).card := by
    have q1 := (mem_erase.mp q).2
    rw [← (info k q1).1]
    apply card_le_card
    intro o o1
    obtain ⟨⟨ne1,oo⟩,e⟩ := mem_nach.mp o1
    exact mem_nach.mpr ⟨⟨ne1,mem_erase.mpr ⟨by rintro rfl;exact no k q1 e,oo⟩⟩,e⟩
  have d := Disjoint.mono (erase_subset j Y) (erase_subset i X) w.dis
  have cx : (X.erase i).card = 2 := by rw [card_erase_of_mem m,x]
  apply r.sechs (by rw [card_union_of_disjoint d,cx,card_erase_of_mem z,y])
  · have := anz_union_ge f a d la
    rw [cx] at this
    omega
  have := anz_union_ge f b d lb
  rw [cx] at this
  omega
