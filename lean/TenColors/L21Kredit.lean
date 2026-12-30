/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Gemeinsam

open Finset
namespace Kern.ZN.L21
open Neuner Feld
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a : Fin 3} {X Y S T L : Stelle21} {i j : Punkt}

theorem Dicht.doppelt (h : Dicht f B a) (x : X.card = 9)
    (u : 4 ≤ (erben B (X.erase i)).card) (v : 4 ≤ (erben B (X.erase j)).card) : i = j := by
  by_contra n
  let U := erben B (X.erase i)
  let V := erben B (X.erase j)
  have p : U ∩ V ⊆ {X} := by
    intro Q m
    obtain ⟨b,c⟩ := mem_inter.mp m
    obtain ⟨w,t⟩ := mem_filter.mp b
    have d := (mem_filter.mp c).2
    have q : X ⊆ Q := by
      intro k y
      by_cases ki : k = i
      · exact d (mem_erase.mpr ⟨ki ▸ n,y⟩)
      exact t (mem_erase.mpr ⟨ki,y⟩)
    exact mem_singleton.mpr (eq_of_subset_of_card_le q ((h.feld.nine Q w).trans x.symm).le).symm
  have b : U ∪ V ⊆ B := union_subset (filter_subset _ _) (filter_subset _ _)
  have e := (card_le_card b).trans h.feld.few
  have r := card_le_card p
  rw [card_singleton] at r
  have := card_union_add_card_inter U V
  change 4 ≤ U.card at u
  change 4 ≤ V.card at v
  omega

theorem Dicht.neun (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 9) :
    19 ≤ anz f X a := by
  have q (i) (m : i ∈ X) := h.acht z ((erase_subset i X).trans s)
    (by rw [card_erase_of_mem m,x])
  by_cases e : ∃ i ∈ X, anz f (X.erase i) a ≤ 14
  · obtain ⟨i,m,v⟩ := e
    have b := (q i m).1
    have t := (q i m).2 v
    have y (j) (n : j ∈ X.erase i) : 15 ≤ anz f (X.erase j) a := by
      by_contra! no
      exact (mem_erase.mp n).1 (h.doppelt x ((q j (mem_erase.mp n).2).2 (by omega)) t)
    have r := sum_le_sum (s := X.erase i) (f := fun _ => 15) y
    have p := sum_anz f a X
    rw [← add_sum_erase _ _ m, x] at p
    rw [sum_const,smul_eq_mul,card_erase_of_mem m,x] at r
    omega
  push Not at e
  have u := schritt (f := f) (A := a) (X := X) 15 (fun i m => e i m)
  rw [x] at u
  omega

theorem Dicht.neun_r (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 9) :
    21 ≤ 1*anz f X a + 2*Feld.rest B X := by
  by_cases v : X ∈ B
  · have := h.neun z s x
    have r : 0 < Feld.rest B X :=
      card_pos.mpr ⟨X,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.rfl,x⟩,v⟩⟩
    omega
  have := h.gut _ x v
  omega

theorem Dicht.zehn_r (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 10) :
    27 ≤ 1*anz f X a + 1*Feld.rest B X := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 1 2 21
    (fun i m => h.neun_r z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  omega

theorem Dicht.elf_r (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 11) :
    165 ≤ 5*anz f X a + 1*Feld.rest B X := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 1 1 27
    (fun i m => h.zehn_r z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.feld.rest_le X
  omega

theorem Dicht.zwoelf (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 12) :
    40 ≤ anz f X a := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 5 1 165
    (fun i m => h.elf_r z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.feld.rest_le X
  omega

end
end Kern.ZN.L21
