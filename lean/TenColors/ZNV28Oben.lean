/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM19

open Finset
namespace Kern.ZN.V28

theorem single (B : ∀ s, Aus 7 18 3 5 s) {k : ℕ} {c : Finset (Fin 19) → Fin k} {P L H : Finset (Fin k)}
    (st : System c P L H) (cp : P.card = 7) (cl : L.card = 2) (ch : H.card = 5)
    {X : Finset (Fin 19)} (x : X.card = 1) : c X ∈ L := by
  by_contra new
  have o : Offen X := offen_iff.mpr (by omega)
  obtain ⟨e,_,_,z⟩ := st.ausschnitt (L' := insert (c X) L) (H' := H)
    (n := 18) (subset_univ X) (by rw [card_univ,Fintype.card_fin];omega)
    (fun s m => (mem_insert.mp m).elim (fun a => .inr ⟨X,o,a.symm,Subset.rfl⟩)
      (fun a => .inl a)) (fun _ m => .inl m)
  exact (B _) k _ _ _ _ z cp (by rw [card_insert_of_notMem new,cl]) ch rfl

theorem single_color (B : ∀ s, Aus 7 18 3 5 s) {k : ℕ} {c : Finset (Fin 19) → Fin k} {P H : Finset (Fin k)}
    {t b : Fin k} (st : System c P {b,t} H) (cp : P.card = 7) (ch : H.card = 5)
    (bt : b ≠ t) (th : t ∈ H) (clean : ∀ X, X.card = 1 → c X ≠ t) : False := by
  have one X (hx : X.card = 1) : c X = b :=
    (mem_insert.mp (single B st cp (card_pair bt) ch hx)).resolve_right
      (fun m => clean X hx (mem_singleton.mp m))
  have block (X : Finset (Fin 19)) (big : 6 ≤ X.card) :
      Sechs c b fun x => Offen x ∧ x ⊂ X := by
    refine sechs_ebene (r := 1) (F := X.powersetCard 1)
      (by rw [card_powersetCard,Nat.choose_one_right];exact big) ?_
      (fun _ m => (mem_powersetCard.mp m).2)
    intro Y m
    obtain ⟨l,r⟩ := mem_powersetCard.mp m
    exact ⟨one Y r,offen_iff.mpr (by omega),echt l (by omega)⟩
  have low : b ∈ ({b,t} : Finset (Fin k)) := mem_insert_self _ _
  have no := st.gesperrt_einseitig low (block univ (by simp))
  refine M19.result st cp (card_pair bt) ch (by simp [no,th]) ?_
  intro X o m
  have eq := (mem_insert.mp (mem_sdiff.mp m).1).resolve_right (fun g =>
    (mem_sdiff.mp m).2 (mem_singleton.mp g ▸ th))
  by_contra! big
  exact st.gesperrt low (block X big) o (Subset.refl _) eq

variable {k : ℕ} {c : Finset (Fin 28) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}
structure Data (c : Finset (Fin 28) → Fin k) (P L H : Finset (Fin k)) : Prop where
  st : System c P L H
  p10 : P.card = 10
  l4 : L.card = 4
  h5 : H.card = 5
  s1 : (L ∩ H).card = 1
  old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L
  base : ∀ s, Aus 7 18 3 5 s
  four : Stufe 9 24 3 5 1
  six : Stufe 8 22 2 5 1

def Block (c : Finset (Fin 28) → Fin k) (L H : Finset (Fin k)) (X : Finset (Fin 28)) :=
  ∀ s ∈ L \ H, Sechs c s fun y => Offen y ∧ y ⊂ X

theorem Data.bad (h : Data c P L H) (hT : L ∩ H = {t}) {X : Finset (Fin 28)}
    (x9 : X.card = 9) (sp : Block c L H X) (nt : c X ≠ t)
    (ten : ∀ Y, X ⊆ Y → Y.card = 10 → c Y ≠ t) : False := by
  obtain ⟨_,_,e,out,_,st⟩ := h.st.sperren (n := 19) sdiff_subset
    (offen_iff.mpr (by omega)) (by omega) sp
  have sz : (P \ (L \ H)).card = 7 := by
    rw [card_sdiff_of_subset (sdiff_subset.trans h.st.teilL),Diff,h.p10,h.l4,h.s1]
  have u : L \ (L \ H) = {t} := by rw [← hT];ext; simp
  rw [u] at st
  refine single_color h.base st sz h.h5 nt (Eins8.t_mem hT).2 ?_
  intro Y y
  have d : Disjoint X (Y.map e) := disjoint_right.mpr fun _ m => by
    obtain ⟨i,_,rfl⟩ := mem_map.mp m
    exact out i
  exact ten (X ∪ Y.map e) subset_union_left (by rw [card_union_of_disjoint d,card_map];omega)
end Kern.ZN.V28
