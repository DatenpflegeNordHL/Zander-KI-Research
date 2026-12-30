/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Aussen

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem Rahmen.c_fuenf (r : Rahmen f E a b c) (y : Y.card = 5) (g : 6 ≤ anz f Y b) :
    anz f Y c ≤ 2 := by
  by_contra! k
  have x : Yᶜ.card = 16 := by rw [card_compl,y];decide
  have d : Disjoint Y Yᶜ := disjoint_compl_right
  have e : anz f Y c = 3 := by
    obtain ⟨Q,s,q,t⟩ := elf r.feld (X := Yᶜ) (by omega) c
    have l : (Y ∪ Q).card = 7 := by rw [card_union_of_disjoint (d.mono_right s),y,q]
    have h := r.klein7 l (g.trans (anz_mono subset_union_left _))
    rw [anz_union f c (d.mono_right s)] at h
    have := anz_pos q t
    omega
  obtain ⟨L,u,l,p,v⟩ := r.aussen y g k d x
  have no : OhneDrei f c L := by
    intro Z s z
    have h := d.mono_right (s.trans u)
    have w : (Y ∪ Z).card ≤ 8 := by rw [card_union_of_disjoint h];omega
    have t := r.klein8 w (g.trans (anz_mono subset_union_left _))
    rw [anz_union f c h] at t
    omega
  obtain ⟨T,s,t,w⟩ := halb no p 8 (by omega)
  obtain ⟨S,j,m,bare⟩ := drei_frei y e
  have dis := Disjoint.mono j (s.trans u) d
  have all : Frei f c (S ∪ T) := by
    rw [← anz_null,anz_union f c dis,anz_null.mpr w,anz_null.mpr bare,zero_add,zero_add]
    refine sum_eq_zero fun i mi => Nat.eq_zero_of_le_zero ?_
    exact (card_le_card (nach_mono f c i j)).trans (v i (s mi)).le
  have h := elf_frei r.feld all
  rw [card_union_of_disjoint dis] at h
  omega
