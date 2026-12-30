/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZBaum

open Finset
namespace Kern.ZN.Vier
abbrev X := Finset (Fin 22)
set_option maxHeartbeats 600000

theorem graph (E F : Fam 22) (g : Eins8Graph univ E) (es : E.card ≤ 20)
    (fs : F.card ≤ 20) (six : ∀ S ∈ F, S.card = 6)
    (cover : ∀ S ∈ F, ∃ e ∈ E, e ⊆ S)
    (get : ∀ Y : X, Y.card = 9 → ∀ e : X, (∀ a ∈ E, a ⊆ Y → a = e) →
      ∃ S ∈ F, S ⊆ Y) : False := by
  let V : X := univ
  have v : V.card = 22 := by simp [V]
  have no (Y : X) (y : Y.card = 9) (n : ∀ a ∈ E, ¬ a ⊆ Y) : False := by
    obtain ⟨S,hS,s⟩ := get Y y ∅ (fun a ha q => (n _ ha q).elim)
    obtain ⟨e,he,r⟩ := cover _ hS
    exact n _ he (r.trans s)
  have size (W : X) (D : Fam 22) (h : Eins8Graph W D)
      (ex : ∀ a ∈ E, a ⊆ W → a ∈ D) : 2*W.card ≤ D.card + 24 := by
    obtain ⟨U,uw,free,b⟩ := eins8_unabh 2 _ rfl h
    by_contra! h
    obtain ⟨Y,yu,y⟩ := exists_subset_card_eq (by omega : 9 ≤ U.card)
    exact no Y y fun a ha q => free a (ex _ ha (q.trans (yu.trans uw))) (q.trans yu)
  have em : E.card = 20 := by
    have := size V E g (fun _ m _ => m)
    omega
  have deg (x) : eins8Grad E x ≤ 2 := by
    have b := size (V.erase x) _ (g.ohne x) fun a m q =>
      mem_filter.mpr ⟨m,fun h => (mem_erase.mp (q h)).1 rfl⟩
    rw [card_erase_of_mem (mem_univ _),v] at b
    have := eins8_ohne_card E x
    omega
  have find (e) (_he : e ∈ E) (W : X) (D : Fam 22) (h : Eins8Graph W D)
      (ex : ∀ a ∈ E, a ⊆ W → a ≠ e → a ∈ D) (b : D.card + 24 < 2*W.card) :
      ∃ S ∈ F, S ⊆ W ∧ e ⊆ S ∧ ∀ a ∈ E, a ⊆ S → a = e := by
    obtain ⟨U,uw,free,t⟩ := eins8_unabh 2 _ rfl h
    obtain ⟨Y,yu,y⟩ := exists_subset_card_eq (by omega : 9 ≤ U.card)
    have one (a) (ha : a ∈ E) (q : a ⊆ Y) : a = e :=
      by_contra fun z => free a (ex _ ha (q.trans (yu.trans uw)) z) (q.trans yu)
    obtain ⟨S,hS,s⟩ := get Y y e one
    obtain ⟨a,ha,r⟩ := cover _ hS
    refine ⟨S,hS,s.trans (yu.trans uw),?_,fun a ha r => one a ha (r.trans s)⟩
    rwa [one _ ha (r.trans s)] at r
  have hit (e : X) : ∃ S : X, e ∈ E → S ∈ F ∧ e ⊆ S ∧ ∀ a ∈ E, a ⊆ S → a = e := by
    by_cases m : e ∈ E
    · obtain ⟨S,u,_,a,b⟩ := find e m V (E.erase e) (fun _ he => g _ (mem_of_mem_erase he))
        (fun _ he _ ne => mem_erase.mpr ⟨ne,he⟩) (by rw [card_erase_of_mem m];omega)
      exact ⟨S,fun _ => ⟨u,a,b⟩⟩
    exact ⟨∅,fun z => (m z).elim⟩
  choose S hS using hit
  have all : E.image S = F := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun e he => (hS e he).1) ?_
    have inj : Set.InjOn S E := by
      intro a ha b hb eq
      exact (hS b hb).2.2 a ha (by rw [← eq];exact (hS a ha).2.1)
    rw [card_image_of_injOn inj]
    omega
  let low := V.filter (fun x => eins8Grad E x ≤ 1)
  have small (e) (he : e ∈ E) : S e \ e ⊆ low := by
    intro x hx
    obtain ⟨xs,xe⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! hi
    have eq : e ∈ eins8Ohne E x := mem_filter.mpr ⟨he,xe⟩
    obtain ⟨U,u,sub,_,uniq⟩ := find e he (V.erase x) ((eins8Ohne E x).erase e)
      (fun a m => g.ohne x a (mem_of_mem_erase m))
      (fun a m q ne => mem_erase.mpr ⟨ne,mem_filter.mpr ⟨m,fun h => (mem_erase.mp (q h)).1 rfl⟩⟩)
      (by rw [card_erase_of_mem eq,card_erase_of_mem (mem_univ _),v];have := eins8_ohne_card E x;omega)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (show U ∈ E.image S by rwa [all])
    have := uniq a ha (hS a ha).2.1
    subst a
    exact (mem_erase.mp (sub xs)).1 rfl
  have four (e) (he : e ∈ E) : (S e \ e).card = 4 := by
    rw [card_sdiff_of_subset (hS e he).2.1,six _ (hS e he).1,(g e he).1]
  have sum : ∑ x ∈ V, eins8Grad E x = 40 := by
    simp only [eins8Grad,card_filter]
    rw [sum_comm]
    have eq (a) (ha : a ∈ E) : (V.filter (· ∈ a)).card = 2 := by
      rw [show V.filter (· ∈ a) = a by ext; simp [V],(g a ha).1]
    simp_rw [← card_filter]
    calc
      _ = ∑ _ ∈ E, 2 := sum_congr rfl eq
      _ = 40 := by simp [em]
  have low_sub : low ⊆ V := filter_subset _ _
  have bound := sum_le_sum (s := V \ low) (f := eins8Grad E)
    (g := fun _ => 2) (fun x _ => deg x)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset low_sub,v] at bound
  have b := sum_le_sum (s := low) (f := eins8Grad E)
    (g := fun _ => 1) (fun _ m => (mem_filter.mp m).2)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
  rw [← sum_sdiff low_sub] at sum
  have sz := card_le_card low_sub
  have zero (x) (hx : x ∈ low) : eins8Grad E x = 0 := by
    by_contra! pos
    obtain ⟨a,ma⟩ := card_pos.mp (Nat.pos_of_ne_zero pos : 0 < (E.filter fun e => x ∈ e).card)
    obtain ⟨ha,xa⟩ := mem_filter.mp ma
    have eq := eq_of_subset_of_card_le (small a ha) (by rw [four a ha];omega)
    exact (mem_sdiff.mp (show x ∈ S a \ a by rwa [eq])).2 xa
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < E.card)
  have := card_le_card (small e he)
  rw [four e he] at this
  rw [sum_eq_zero zero] at sum
  omega
end Kern.ZN.Vier
