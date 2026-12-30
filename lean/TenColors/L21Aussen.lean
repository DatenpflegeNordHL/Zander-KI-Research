/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Schnitt

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem Rahmen.aussen (r : Rahmen f E a b c) (y : Y.card = 5) (g : 6 ≤ anz f Y b)
    (k : 3 ≤ anz f Y c) (d : Disjoint Y X) (x : X.card = 16) :
    ∃ L ⊆ X, L.card = 15 ∧ (schwer f c L).card ≤ 4 ∧ ∀ j ∈ L, (nach f Y c j).card = 0 := by
  have bad (S : Stelle21) (s : S ⊆ X) (p : S.card = 4) (q : 6 ≤ anz f (Y ∪ S) c) : Y ∪ S ∈ E := by
    by_contra v
    have e : (Y ∪ S).card = 9 := by rw [card_union_of_disjoint (d.mono_right s),y,p]
    have := r.klein9 e v (g.trans (anz_mono subset_union_left _))
    omega
  have exc : ∀ S ∈ schwer f c X, Y ∪ S ∈ E := by
    intro S m
    obtain ⟨⟨s,p⟩,q⟩ := mem_schwer.mp m
    apply bad S s p
    rw [anz_union f c (d.mono_right s)]
    omega
  suffices z : ∃ i ∈ X, ((schwer f c (X.erase i)).Nonempty → ∃ D ∈ E, i ∈ D) ∧
      ∀ j ∈ X.erase i, (nach f Y c j).card = 0 by
    obtain ⟨i,m,v,l⟩ := z
    exact ⟨X.erase i,erase_subset _ _,by rw [card_erase_of_mem m,x],schwer_vier r.feld d exc m v,l⟩
  by_cases link : ∃ i ∈ X, 0 < (nach f Y c i).card
  · obtain ⟨i,m,t⟩ := link
    refine ⟨i,m,?_,?_⟩
    · rintro ⟨S,u⟩
      obtain ⟨⟨s,p⟩,q⟩ := mem_schwer.mp u
      obtain ⟨T,v,l,h⟩ := zwei_von_drei p q
      have n : i ∉ T := fun w => notMem_erase i X (s (v w))
      have sub := insert_subset m (v.trans (s.trans (erase_subset _ _)))
      refine ⟨Y ∪ insert i T,bad _ sub (by rw [card_insert_of_notMem n,l]) ?_,
        mem_union_right _ (mem_insert_self _ _)⟩
      rw [anz_union f c (d.mono_right sub),sum_insert n,plus_grad f c n]
      omega
    intro j z
    obtain ⟨ne,u⟩ := mem_erase.mp z
    have sub : {j,i} ⊆ X := insert_subset u (singleton_subset_iff.mpr m)
    have e : (Y ∪ {j,i}).card = 7 := by
      rw [card_union_of_disjoint (d.mono_right sub),y,card_pair_eq_two_iff.mpr ne]
    have l := r.klein7 e (g.trans (anz_mono subset_union_left _))
    rw [anz_union f c (d.mono_right sub),sum_insert (by simpa using ne),sum_singleton] at l
    omega
  have zero (i) (m : i ∈ X) : (nach f Y c i).card = 0 := by
    by_contra! p
    exact link ⟨i,m,by omega⟩
  by_cases any : (schwer f c X).Nonempty
  · obtain ⟨S,u⟩ := any
    obtain ⟨⟨s,p⟩,_⟩ := mem_schwer.mp u
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨i,s m,fun _ => ⟨_,exc S u,mem_union_right Y m⟩,fun j v => zero j (mem_erase.mp v).2⟩
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < X.card by omega)
  exact ⟨i,m,fun u => (any (u.mono (schwer_mono _ _ (erase_subset _ _)))).elim,
    fun j v => zero j (mem_erase.mp v).2⟩
