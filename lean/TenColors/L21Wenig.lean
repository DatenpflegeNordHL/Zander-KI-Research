/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Sechser

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {x : Punkt}

theorem Lage.keine (l : Lage f B Y a b c)
    (u : ∀ i ∈ X, (neu f a c Y i).card = 0) (v : Frei f c X) : Frei f c (Y ∪ X) := by
  intro Q s q w
  have n : ¬ Q ⊆ Y := fun p => l.ac (Option.some.inj ((l.rein _ p q).symm.trans w))
  obtain ⟨i,m,p⟩ := not_subset.mp n
  have ix := (mem_union.mp (s m)).resolve_left p
  have t : Q ⊆ insert i Y := by
    obtain ⟨j,e⟩ := card_eq_one.mp
      (show (Q.erase i).card = 1 by rw [card_erase_of_mem m,q])
    rw [← insert_erase m,e] at s ⊢
    have jx := singleton_subset_iff.mp (insert_subset_iff.mp s).2
    rcases mem_union.mp jx with jy|jx
    · exact insert_subset_insert _ (singleton_subset_iff.mpr jy)
    apply False.elim
    apply v Q _ q w
    rw [← insert_erase m,e]
    exact insert_subset ix (singleton_subset_iff.mpr jx)
  have z : Form f a Q := Or.inl ⟨q,fun g => l.ac (Option.some.inj (g.symm.trans w))⟩
  have k := card_pos.mpr (show (neu f a c Y i).Nonempty from ⟨Q,mem_n.mpr ⟨⟨t,z,w⟩,m⟩⟩)
  rw [u i ix] at k
  omega

theorem elf_frei (h : Feld f B) (v : Frei f c X) : X.card ≤ 10 := by
  by_contra! no
  obtain ⟨Q,u,q,t⟩ := elf h no c
  exact v Q u q t

theorem Lage.viele (l : Lage f B Y a b c) : 3 ≤ (treffer f a c Y).card := by
  have base := grund l.feld l.ab l.ac l.bc l.rein l.fuenf
  have all : Yᶜ.card = 16 := by rw [card_compl,l.fuenf];decide
  have d : Disjoint Y Yᶜ := disjoint_compl_right
  by_contra! no
  by_cases t : 2 ≤ (treffer f a c Y).card
  · let D := Yᶜ.filter fun i => 1 ≤ (neu f a c Y i).card
    have e : D ⊆ Yᶜ := filter_subset _ _
    have n := l.fuenf_max (Disjoint.mono_right e d) (fun i m => (mem_filter.mp m).2) t
    let X := Yᶜ \ D
    have k : 11 ≤ X.card := by
      unfold X
      rw [card_sdiff_of_subset e,all]
      omega
    have dx : Disjoint Y X := Disjoint.mono_right sdiff_subset d
    have u (i) (m : i ∈ X) : (neu f a c Y i).card = 0 := by
      obtain ⟨h,n⟩ := mem_sdiff.mp m
      exact Nat.eq_zero_of_not_pos (fun v => n (mem_filter.mpr ⟨h,v⟩))
    have z := l.sechs dx (by omega) (by
      intro i m
      have p := disjoint_right.mp dx m
      have w := zuwachs l.feld l.ab l.ac l.bc l.rein l.fuenf p
      rw [u i m] at w
      exact l.zwang p (by omega))
    obtain ⟨V,s,sz,v⟩ := weg f X c
    have dv := Disjoint.mono_right s dx
    have y := elf_frei l.feld (l.keine (fun i m => u i (s m)) v)
    rw [card_union_of_disjoint dv,l.fuenf] at y
    omega
  let D := Yᶜ.filter fun i => 2 ≤ (neu f a c Y i).card
  have e : D ⊆ Yᶜ := filter_subset _ _
  have n := l.wenig (Disjoint.mono_right e d) 2 (fun i m => (mem_filter.mp m).2) (by omega)
  let X := Yᶜ \ D
  have k : 14 ≤ X.card := by
    unfold X
    rw [card_sdiff_of_subset e,all]
    omega
  have dx : Disjoint Y X := Disjoint.mono_right sdiff_subset d
  have z := l.sechs dx (by omega) (by
    intro i m
    obtain ⟨v,q⟩ := mem_sdiff.mp m
    have p := mem_compl.mp v
    have w := zuwachs l.feld l.ab l.ac l.bc l.rein l.fuenf p
    have a1 : ¬ 2 ≤ (neu f a c Y i).card := fun g => q (mem_filter.mpr ⟨v,g⟩)
    exact l.zwang p (by omega))
  obtain ⟨V,_,sz,v⟩ := weg f X c
  have := elf_frei l.feld v
  omega
end
end Kern.ZN.L21
