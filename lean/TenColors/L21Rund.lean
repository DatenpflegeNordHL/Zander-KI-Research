/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Zwoelf

open Finset
namespace Kern.ZN.L21
open Neuner Feld
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a : Fin 3} {X L : Stelle21}

theorem Dicht.a13 (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 13) :
    147 ≤ 3*anz f X a + 1*Feld.rest B X := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 2 1 82
    (fun i m => h.zwoelf_r z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.feld.rest_le X
  omega

theorem Dicht.a14 (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 14) :
    116 ≤ 2*anz f X a + 1*Feld.rest B X := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 3 1 147
    (fun i m => h.a13 z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.feld.rest_le X
  omega

theorem Dicht.a15 (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 15) :
    268 ≤ 4*anz f X a + 1*Feld.rest B X := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 2 1 116
    (fun i m => h.a14 z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.feld.rest_le X
  omega

theorem Dicht.a16 (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 16) :
    385 ≤ 5*anz f X a + 1*Feld.rest B X := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 4 1 268
    (fun i m => h.a15 z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.feld.rest_le X
  omega

theorem Dicht.a17 (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 17) :
    264 ≤ 3*anz f X a + 1*Feld.rest B X := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 5 1 385
    (fun i m => h.a16 z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.feld.rest_le X
  omega

theorem Dicht.a18 (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 18) :
    99 ≤ anz f X a := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 3 1 264
    (fun i m => h.a17 z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.feld.rest_le X
  omega

theorem Dicht.a19 (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 19) :
    111 ≤ anz f X a := by
  have u := schritt (f := f) (A := a) (X := X) 99
    (fun i m => h.a18 z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  omega

theorem Dicht.a20 (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 20) :
    124 ≤ anz f X a := by
  have u := schritt (f := f) (A := a) (X := X) 111
    (fun i m => h.a19 z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  omega

theorem Dicht.a21 (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 21) :
    138 ≤ anz f X a := by
  have u := schritt (f := f) (A := a) (X := X) 124
    (fun i m => h.a20 z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  omega

theorem Dicht.vier (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 14) :
    ∃ S ⊆ X, S.card = 4 ∧ Rein f a S := by
  have u := kredit (f := f) (B := B) (A := a) (X := X) 3 1 147
    (fun i m => h.a13 z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.feld.rest_le X
  obtain ⟨i,m,v⟩ := nach_gross (f := f) (X := X) (a := a) (k := 8) (by omega)
  obtain ⟨T,t,u⟩ := exists_subset_card_eq (show 9 ≤ (nach f X a i).card from v)
  have st := (t.trans (nach_sub _ _ _ _)).trans s
  obtain ⟨Q,q,e,c⟩ := z.drei st u (h.neun z st u)
  exact ergaenze (q.trans t) c m e

theorem Dicht.ende (h : Dicht f B a) (z : Eng f a univ) : False := by
  have x : (univ : Stelle21).card = 21 := by simp [Punkt]
  have := h.a21 z (Subset.refl _) x
  obtain ⟨i,m,v⟩ := nach_gross (f := f) (X := univ) (a := a) (k := 13) (by omega)
  obtain ⟨T,t,u⟩ := exists_subset_card_eq (show 14 ≤ (nach f univ a i).card from v)
  obtain ⟨Q,q,e,c⟩ := h.vier z (subset_univ T) u
  obtain ⟨S,_,sc,w⟩ := ergaenze (q.trans t) c m e
  exact kein_fuenf h.feld sc w

end
end Kern.ZN.L21
