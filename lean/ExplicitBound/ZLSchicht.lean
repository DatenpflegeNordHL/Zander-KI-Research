/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMaximal

open Finset
namespace ZL.Zahl
variable {d k B i j n r : ℕ} {c : Finset (Fin d) → Fin k} {a b : Fin k}
  {X Y W U : Finset (Fin d)} {x : Fin d}

def Muster (c : Finset (Fin d) → Fin k) (a : Fin k)
    (W : Finset (Fin d)) (i j : ℕ) : Prop :=
  ∃ T V, Disjoint T V ∧ T ∪ V ⊆ W ∧ T.card = i ∧ V.card = j ∧ Rot c a T (T ∪ V)

theorem Muster.mehr (h : Muster c a W i j) (red : Kontakt c U x a W) :
    Muster c a U (i+1) j := by
  obtain ⟨T,V,dis,tw,ti,vj,rot⟩ := h
  have xt : x ∉ T := fun hx => red.aussen (tw (mem_union_left _ hx))
  have xv : x ∉ V := fun hx => red.aussen (tw (mem_union_right _ hx))
  refine ⟨insert x T,V,disjoint_insert_left.mpr ⟨xv,dis⟩,?_,
    (card_insert_of_notMem xt).trans (congrArg (· + 1) ti),vj,?_⟩
  · rw [insert_union]
    exact insert_subset red.mitte (tw.trans red.sub)
  · intro y hy z hz ne
    rw [insert_union] at hz
    rcases mem_insert.mp hy with rfl|hyt
    · exact red.farbe z (tw ((mem_insert.mp hz).resolve_left ne.symm))
    rcases mem_insert.mp hz with rfl|hzv
    · rw [pair_comm]
      exact red.farbe y (tw (mem_union_left _ hyt))
    exact rot y hyt z hzv ne

def Schicht (c : Finset (Fin d) → Fin k) (a : Fin k)
    (W : Finset (Fin d)) (n i j : ℕ) : Prop :=
  ∀ X ⊆ W, X.card = n → Muster c a X i j

theorem start_drei (c : Finset (Fin d) → Fin k) (a : Fin k) (W : Finset (Fin d)) :
    Schicht c a W 3 0 3 := by
  intro X _ hx
  exact ⟨∅,X,by simp,by simp,rfl,hx,by simp [Rot]⟩

theorem start_eins (c : Finset (Fin d) → Fin k) (a : Fin k) (W : Finset (Fin d)) :
    Schicht c a W 1 1 0 := by
  intro X _ hx
  obtain ⟨x,rfl⟩ := card_eq_one.mp hx
  exact ⟨{x},∅,by simp,by simp,card_singleton _,rfl,by simp [Rot]⟩

theorem Schicht.schritt (h : Schicht c a W r i j)
    (s : ∀ X ⊆ W, X.card = n → Erfolg c a X r) :
    Schicht c a W n (i+1) j := by
  intro X xw xn
  obtain ⟨_,_,V,vx,sz,kont⟩ := s X xw xn
  exact (h V (vx.trans xw) sz).mehr kont

theorem Schicht.grenze (h : Schicht c a W n i j)
    (red : Kontakt c U x a W) (ex : Ausschluss c U (i+1) j) : W.card < n := by
  by_contra! nw
  obtain ⟨V,vw,nv⟩ := exists_subset_card_eq nw
  obtain ⟨T,A,dis,tu,sz,az,rot⟩ := (h V vw nv).mehr (red.teil vw)
  exact ex a T A dis tu sz az rot

end ZL.Zahl
