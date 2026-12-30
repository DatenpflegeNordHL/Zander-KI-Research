/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Kredit

open Finset
namespace Kern.ZN.L21
open Neuner Feld
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a : Fin 3} {X Y S T L : Stelle21} {i j : Punkt}

theorem rest_mono (B : Finset Stelle21) (p : Y ⊆ X) : Feld.rest B Y ≤ Feld.rest B X :=
  card_le_card (filter_subset_filter _ (powersetCard_mono p))

theorem marken (x : X.card = 12) (r : Feld.rest B X ≤ 1) (e : anz f X a = 40)
    (u : ∀ i ∈ X, Neuner.grad f X a i ≤ 7) :
    ∃ V ⊆ X, V.card = 5 ∧ ∀ i ∈ V, Neuner.grad f X a i = 7 ∧ Feld.rest B (X.erase i) = 0 := by
  let p := fun i => Neuner.grad f X a i = 7 ∧ Feld.rest B (X.erase i) = 0
  have b (i) (m : i ∈ X) :
      Neuner.grad f X a i ≤ 6 + Feld.rest B (X.erase i) + if p i then 1 else 0 := by
    have := u i m
    unfold p
    split <;> omega
  have t := sum_le_sum (s := X) b
  rw [grad_summe,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_rest,x,e] at t
  have eq : (X.filter p).card = ∑ i ∈ X, if p i then 1 else 0 := by
    rw [card_filter]
  obtain ⟨V,s,n⟩ := exists_subset_card_eq (show 5 ≤ (X.filter p).card by rw [eq];omega)
  exact ⟨V,s.trans (filter_subset _ _),n,fun _ m => (mem_filter.mp (s m)).2⟩

theorem Dicht.zwoelf_r (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 12) :
    82 ≤ 2*anz f X a + 1*Feld.rest B X := by
  have := h.zwoelf z s x
  by_contra! no
  have r : Feld.rest B X ≤ 1 := by omega
  have e : anz f X a = 40 := by omega
  have u (i) (m : i ∈ X) : Neuner.grad f X a i ≤ 7 := by
    have g := h.elf_r z ((erase_subset i X).trans s) (by rw [card_erase_of_mem m,x])
    have := (rest_mono B (erase_subset i X)).trans r
    have := anz_ohne (f := f) X a i
    omega
  obtain ⟨V,vs,t,v⟩ := marken x r e u
  apply kein_fuenf (a := a) h.feld t
  intro Q w q
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp q
  have im := insert_subset_iff.mp w
  have jm := singleton_subset_iff.mp im.2
  obtain ⟨gi,_⟩ := v i im.1
  obtain ⟨gj,rj⟩ := v j jm
  have yi := vs im.1
  have yj := vs jm
  have it : i ∈ X.erase j := mem_erase.mpr ⟨ne,yi⟩
  have p := h.zehn_r z ((erase_subset i (X.erase j)).trans ((erase_subset j X).trans s))
    (by rw [card_erase_of_mem it,card_erase_of_mem yj,x])
  have := rest_mono B (erase_subset i (X.erase j))
  by_contra n
  have := grad_gleich yi ne n
  have := anz_ohne (f := f) X a j
  have := anz_ohne (f := f) (X.erase j) a i
  omega

end
end Kern.ZN.L21
