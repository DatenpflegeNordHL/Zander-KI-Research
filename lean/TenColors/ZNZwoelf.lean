/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR12AAlle
import TenColors.ZNR12BAlle
import TenColors.ZNWortBeweis
import TenColors.ZNR22

open Finset
namespace Kern.ZN
open Wort

theorem zwoelfA : Aus 9 12 7 8 6 := by
  intro k c P L H st cp cl ch cs
  have a : (L \ H).card = 1 := by rw [Diff,cl,cs]
  have b : (H \ L).card = 2 := by rw [Diff,ch,inter_comm,cs]
  obtain ⟨U,V,_,eq⟩ := card_eq_two.mp b
  have sub : ({U,V} : Finset _) ⊆ H := eq ▸ sdiff_subset
  have no : P = L ∪ H := by
    have := card_union_add_card_inter L H
    exact (eq_of_subset_of_card_le (union_subset st.teilL st.teilH) (by omega)).symm
  let S : ℕ → Finset (Fin k) := fun j =>
    if j = 0 then L ∩ H else if j = 1 then L \ H else if j = 2 then {U} else {V}
  refine Wort.exclude (c := c) (S := S) (s := r12a.s)
    ⟨st,?_,?_,?_,?_,?_⟩ r12a.correct r12a.ok
  · intro j
    simp only [S,limit,r12a.s]
    split_ifs <;> simp [cs,a]
  · intro j hj
    simp [r12a.s] at hj
    rcases hj with rfl|rfl
    · exact inter_subset_left
    · exact sdiff_subset
  · intro j hj
    simp [r12a.s] at hj
    rcases hj with rfl|rfl|rfl
    · exact inter_subset_right
    · exact singleton_subset_iff.mpr (sub (by simp : U ∈ ({U,V} : Finset _)))
    · exact singleton_subset_iff.mpr (sub (by simp : V ∈ ({U,V} : Finset _)))
  · intro i hi
    rw [no] at hi
    by_cases h : i ∈ L
    · by_cases g : i ∈ H
      · exact ⟨0,by decide,mem_inter.mpr ⟨h,g⟩⟩
      · exact ⟨1,by decide,mem_sdiff.mpr ⟨h,g⟩⟩
    · have z : i ∈ H \ L := mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_left h,h⟩
      rw [eq,mem_insert,mem_singleton] at z
      rcases z with rfl|rfl
      · exact ⟨2,by decide,mem_singleton_self _⟩
      · exact ⟨3,by decide,mem_singleton_self _⟩
  · simp [r12a.s]

theorem zwoelfB : Aus 9 12 7 8 7 := by
  intro k c P L H st cp cl ch cs
  have b : (H \ L).card = 1 := by rw [Diff,ch,inter_comm,cs]
  have a : (P \ H).card = 1 := by rw [card_sdiff_of_subset st.teilH,cp,ch]
  let S : ℕ → Finset (Fin k) := fun j =>
    if j = 0 then L ∩ H else if j = 1 then P \ H else H \ L
  refine Wort.exclude (c := c) (S := S) (s := r12b.s)
    ⟨st,?_,?_,?_,?_,?_⟩ r12b.correct r12b.ok
  · intro j
    simp only [S,limit,r12b.s]
    split_ifs <;> simp [cs,a,b]
  · intro j hj
    simp [r12b.s] at hj
    subst j
    exact inter_subset_left
  · intro j hj
    simp [r12b.s] at hj
    rcases hj with rfl|rfl
    · exact inter_subset_right
    · exact sdiff_subset
  · intro i hi
    by_cases h : i ∈ H
    · by_cases g : i ∈ L
      · exact ⟨0,by decide,mem_inter.mpr ⟨g,h⟩⟩
      · exact ⟨2,by decide,mem_sdiff.mpr ⟨h,g⟩⟩
    · exact ⟨1,by decide,mem_sdiff.mpr ⟨hi,h⟩⟩
  · simp [r12b.s]

theorem neun_drei
    (g14 : Innen 9 14 7 6)
    (r18 : Stufe 8 14 5 6 4 → Innen 9 18 6 4)
    (g26 : Stufe 8 22 3 4 1 → Stufe 7 20 2 4 1 → Innen 9 26 4 1) :
    ∀ s, Aus 9 30 3 3 s := by
  have g : Aus 9 14 7 7 6 :=
    innen (d := 12) ⟨fun _ => zwoelfB.dual, fun _ => zwoelfA.dual⟩ g14
  exact neun_baum zwoelfA zwoelfB g14
    (r18 ⟨fun _ => pad g,fun _ => pad k14⟩) R22.result g26
end Kern.ZN
