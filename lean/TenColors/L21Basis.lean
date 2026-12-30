/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNFeldSieben

open Finset
namespace Kern.ZN.L21
open Neuner Feld

variable {f : Bild21} {B : Finset Stelle21} {i : Fin 3} {X Y : Stelle21}

def Sauber (B : Finset Stelle21) (X : Stelle21) : Prop := ∀ Q ∈ B, ¬ Q ⊆ X

theorem erweitere (h : Feld f B) (x : X.card ≤ 8) :
    ∃ Z : Stelle21, X ⊆ Z ∧ Z.card = 9 ∧ Z ∉ B := by
  obtain ⟨D,s,_,d⟩ := exists_subsuperset_card_eq (subset_univ X) x (by simp [Punkt])
  by_contra! no
  have e : Dᶜ.image (fun i => insert i D) ⊆ B := by
    intro W m
    obtain ⟨j,b,rfl⟩ := mem_image.mp m
    exact no _ (s.trans (subset_insert j D)) (by rw [card_insert_of_notMem (mem_compl.mp b),d])
  have b := (card_le_card e).trans h.few
  rw [card_image_of_injOn,card_compl,d,show Fintype.card Punkt = 21 by simp [Punkt]] at b
  · omega
  intro i hi j _ t
  change insert i D = insert j D at t
  exact (mem_insert.mp (show i ∈ insert j D by rw [← t];simp)).resolve_right (mem_compl.mp hi)

theorem mono (s : X ⊆ Y) (g : GesperrtAlle f i X) : GesperrtAlle f i Y := by
  obtain ⟨F,u,v,w⟩ := g
  exact ⟨F,u,fun Q m => ⟨(v _ m).1,(v _ m).2.1,(v _ m).2.2.trans_subset s⟩,w⟩

theorem zehn (h : Feld f B) (x : X.card = 10) (clean : Sauber B X) (c : Fin 3) :
    ∃ Q ⊆ X, Q.card = 2 ∧ f Q = some c := by
  let e : Fin 10 ↪ Punkt := (X.orderEmbOfFin x).toEmbedding
  have ed (Y : Finset (Fin 10)) : Y.map e ⊆ X := fun z b => by
    obtain ⟨j,_,rfl⟩ := mem_map.mp b
    exact X.orderEmbOfFin_mem x j
  obtain ⟨Q,_,q,u⟩ := Kern.zehn (h.ziehe e (fun Y b t => clean _ b (t.trans (ed _))))
    (X := univ) (by simp) c
  exact ⟨Q.map e,ed Q,by rw [card_map,q],u⟩

theorem elf (h : Feld f B) (x : 11 ≤ X.card) (c : Fin 3) :
    ∃ Q ⊆ X, Q.card = 2 ∧ f Q = some c := by
  obtain ⟨Y,y,s⟩ := exists_subset_card_eq x
  obtain ⟨j,b,t⟩ : ∃ j ∈ Y, Feld.rest B (Y.erase j) = 0 := by
    by_contra! no
    have r := sum_le_sum (s := Y) (f := fun _ => 1)
      (g := fun j => Feld.rest B (Y.erase j)) (fun j m => Nat.pos_of_ne_zero (no j m))
    rw [sum_rest,sum_const,smul_eq_mul,mul_one,s] at r
    have := h.rest_le Y
    omega
  have clean : Sauber B (Y.erase j) := by
    intro Q m u
    have g : 0 < Feld.rest B (Y.erase j) :=
      card_pos.mpr ⟨Q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨u,h.nine Q m⟩,m⟩⟩
    omega
  obtain ⟨Q,u,v,w⟩ := zehn h (by rw [card_erase_of_mem b,s]) clean c
  exact ⟨Q,(u.trans (erase_subset _ _)).trans y,v,w⟩

theorem sauber (h : Feld f B) (x : X.card ≤ 8) :
    ∃ V : Stelle21, V.card = 16 ∧ X ⊆ V ∧ Sauber B V := by
  obtain ⟨Z,s,z,n⟩ := erweitere h x
  obtain ⟨V,u,v,w⟩ := h.auswahl z n
  exact ⟨V,u,s.trans v,w⟩

end Kern.ZN.L21
