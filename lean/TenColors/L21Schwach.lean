/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Marke

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

structure Schwach (f : Bild21) (a b : Fin 3) (Y X : Stelle21) : Prop where
  dis : Disjoint Y X
  drei : X.card = 3
  deck : ∀ i ∈ X, 5 ≤ (nach f Y a i).card + (nach f Y b i).card
  klein : ∀ i ∈ X, anz f Y a + (nach f Y a i).card ≤ 5

theorem Schwach.unten (w : Schwach f a b Y X) (m : i ∈ X) :
    anz f Y a ≤ (nach f Y b i).card := by
  have := w.deck i m
  have := w.klein i m
  omega

theorem Rahmen.schwach (r : Rahmen f E a b c) (y : Y.card = 5) (g : 6 ≤ anz f Y b) :
    ∃ X, Schwach f a b Y X := by
  let V := Yᶜ.filter (Stark f c Y)
  have vs : V ⊆ Yᶜ := filter_subset _ _
  have d : Disjoint Y Yᶜ := disjoint_compl_right
  have vc : V.card ≤ 13 := by
    by_contra! h
    have low : anz f V c ≤ 3 := by
      refine selten r.feld (d.mono_right vs) (by omega) ?_
      intro S s sc k
      exact r.marken y g (d.mono_right (s.trans vs)) sc (fun i m => (mem_filter.mp (s m)).2) k
    obtain ⟨T,_,t,v⟩ := weg f V c
    have := elf_frei r.feld v
    omega
  have l : 3 ≤ (Yᶜ \ V).card := by
    rw [card_sdiff_of_subset vs,card_compl,y,show Fintype.card Punkt = 21 by simp [Punkt]]
    omega
  obtain ⟨X,s,x⟩ := exists_subset_card_eq l
  have dx := d.mono_right (s.trans sdiff_subset)
  have no (i) (m : i ∈ X) : ¬ Stark f c Y i :=
    fun p => (mem_sdiff.mp (s m)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (s m)).1,p⟩)
  refine ⟨X,dx,x,?_,?_⟩
  · intro i m
    have sub : Y ⊆ nach f Y a i ∪ nach f Y b i := by
      intro j t
      have n : i ≠ j := by rintro rfl; exact disjoint_right.mp dx m t
      have q := card_pair_eq_two_iff.mpr n
      rcases r.drei q with e|e|e
      · exact mem_union_left _ (mem_nach.mpr ⟨⟨n.symm,t⟩,e⟩)
      · exact mem_union_right _ (mem_nach.mpr ⟨⟨n.symm,t⟩,e⟩)
      exact (no i m ⟨{i,j},insert_subset_insert i (singleton_subset_iff.mpr t),
        mem_insert_self _ _,q.ge,e⟩).elim
    exact y.ge.trans ((card_le_card sub).trans (card_union_le _ _))
  intro i m
  have n := disjoint_right.mp dx m
  rw [← plus_grad f a n]
  by_contra! h
  have six : (insert i Y).card = 6 := by rw [card_insert_of_notMem n,y]
  exact no i m ⟨_,Subset.rfl,mem_insert_self _ _,by omega,
    r.sechs six h (g.trans (anz_mono (subset_insert _ _) _))⟩
