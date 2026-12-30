/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Loesch

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem Rahmen.fuenfer (r : Rahmen f E a b c) : Fuenfer f b := by
  intro Y y k
  by_contra! h
  obtain ⟨p,q⟩ := r.sieben y k (by omega)
  obtain ⟨X,w⟩ := r.schwach y k
  obtain ⟨T,t,tc,z⟩ := r.loeschen y p q w
  have x := w.drei
  obtain ⟨N,s,l,v⟩ := erweitere r.feld (X := Y ∪ X) (by rw [card_union_of_disjoint w.dis,y,x])
  apply r.frei l v (k.trans (anz_mono (subset_union_left.trans s) _))
  let D : Punkt × Punkt → Stelle21 := fun e => Y.erase e.1 ∪ X.erase e.2
  have inj : Set.InjOn D (↑(T ×ˢ X) : Set (Punkt × Punkt)) := by
    rintro ⟨j,i⟩ u ⟨j',i'⟩ _ e
    obtain ⟨o,m⟩ := mem_product.mp u
    change Y.erase j ∪ X.erase i = Y.erase j' ∪ X.erase i' at e
    apply Prod.ext
    · change j = j'
      by_contra ne
      have ha : j ∈ Y.erase j ∪ X.erase i := e.symm ▸
        mem_union_left _ (mem_erase.mpr ⟨ne,t o⟩)
      exact disjoint_left.mp w.dis (t o)
        (mem_erase.mp ((mem_union.mp ha).resolve_left (notMem_erase _ _))).2
    change i = i'
    by_contra ne
    have ha : i ∈ Y.erase j ∪ X.erase i := e.symm ▸
      mem_union_right _ (mem_erase.mpr ⟨ne,m⟩)
    exact disjoint_right.mp w.dis m
      (mem_erase.mp ((mem_union.mp ha).resolve_right (notMem_erase _ _))).2
  apply sperrt_familie (G := (T ×ˢ X).image D) (by rw [card_image_of_injOn inj,card_product,tc,x]) _ (by omega)
  intro Q mq
  obtain ⟨⟨j,i⟩,u,rfl⟩ := mem_image.mp mq
  obtain ⟨o,m⟩ := mem_product.mp u
  change Y.erase j ∪ X.erase i ⊆ N ∧ _ ∧ _
  refine ⟨(union_subset_union (erase_subset _ _) (erase_subset _ _)).trans s,?_,z j o i m⟩
  change (Y.erase j ∪ X.erase i).card = 6
  rw [card_union_of_disjoint (Disjoint.mono (erase_subset _ _) (erase_subset _ _) w.dis),
    card_erase_of_mem (t o),card_erase_of_mem m,x,y]

theorem dicht (h : Feld f E) : ∃ a, Dicht f E a :=
  dicht_aus_fuenf h (fun _ _ _ r => r.fuenfer)
