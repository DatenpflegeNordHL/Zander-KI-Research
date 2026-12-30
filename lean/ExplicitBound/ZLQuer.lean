/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGradP

open Finset
open scoped BigOperators
namespace ZL
variable {d D F : ℕ} {W T e X Y : Finset (Fin d)} {E R : Finset (Finset (Fin d))}
  {p : Fin d → ℚ} {u v r : ℚ} {x y : Fin d}

def Quer (X Y : Finset (Fin d)) (E : Finset (Finset (Fin d))) : Prop :=
  ∀ e ∈ E, ∃ x ∈ X, ∃ y ∈ Y, e = {x,y}

namespace Quer
variable (h : Quer X Y E)
include h

theorem mono (sub : R ⊆ E) : Quer X Y R := fun e he => h e (sub he)

theorem symm : Quer Y X E := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := h e he
  exact ⟨y,hy,x,hx,pair_comm _ _⟩

theorem sub (dis : Disjoint X Y) : E ⊆ (X ∪ Y).powersetCard 2 := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := h e he
  have ne : x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
  exact mem_powersetCard.mpr ⟨insert_subset (mem_union_left _ hx)
    (singleton_subset_iff.mpr (mem_union_right _ hy)),by simp [ne]⟩

theorem zahl (grad : Grad X E D) : E.card ≤ X.card * D := by
  rw [← Nat.mul_one E.card]
  apply card_mul_le_card_mul (fun f y => y ∈ f)
  · intro f hf
    obtain ⟨x,hx,y,hy,rfl⟩ := h f hf
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simp⟩⟩
  · exact grad

theorem gegen (dis : Disjoint X Y) (hx : x ∈ X) (he : e ∈ E) (xe : x ∈ e)
    (ye : y ∈ e) (ne : y ≠ x) : y ∈ Y := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h e he
  have xb : x ≠ b := fun e => disjoint_left.mp dis hx (e.symm ▸ hb)
  have xa : x = a := (mem_insert.mp xe).resolve_right (fun h => xb (mem_singleton.mp h))
  have yb : y = b := mem_singleton.mp ((mem_insert.mp ye).resolve_left (fun h => ne (h.trans xa.symm)))
  exact yb.symm ▸ hb

theorem ein (dis : Disjoint X Y)
    (px : ∀ a ∈ X, p a = u) (py : ∀ b ∈ Y, p b = v) (he : e ∈ E) :
    (∏ x ∈ e, p x) = u*v := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h e he
  have ne : x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
  rw [prod_pair ne,px _ hx,py _ hy]

theorem rand (dis : Disjoint X Y) (px : ∀ a ∈ X, p a = u) (py : ∀ b ∈ Y, p b = v)
    (up : 0 ≤ u) (vp : 0 ≤ v) (gx : Grad X E F) (gy : Grad Y E D)
    (mr : D*u+F*v ≤ r) : Randwert (X ∪ Y) p E r := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := h e he
  refine ⟨x,y,rfl,?_⟩
  rw [strahl_mittel (h.sub dis) _ (q := v) (fun _ hf xf _ zf ne => py _ (h.gegen dis hx hf xf zf ne)),
    strahl_mittel (h.sub dis) _ (q := u) (fun _ hf yf _ zf ne => px _
      (h.symm.gegen dis.symm hy hf yf zf ne)),add_comm]
  exact (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast gy y hy) up)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast gx x hx) vp)).trans mr

end Quer
end ZL
