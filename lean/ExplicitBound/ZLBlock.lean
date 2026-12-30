/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLSchatten

open Finset
namespace ZL
variable {B d k : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {X Y S : Finset (Fin d)} {b : Fin k} {A : Finset (Finset (Fin d))}

structure Treffer (c : Finset (Fin d) → Fin k) (S : Finset (Fin d)) (b : Fin k)
    (A : Finset (Finset (Fin d))) : Prop where
  ort : ∀ X ∈ A, c X = b ∧ X ⊆ S
  gross : ∀ X ∈ A, 2 ≤ X.card
  anti : ∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y → X = Y

open scoped Classical
noncomputable def beste (c : Finset (Fin d) → Fin k) (S : Finset (Fin d)) (b : Fin k) : ℕ :=
  (S.powerset.powerset.filter (Treffer c S b)).sup card

theorem Treffer.le (h : Treffer c S b A) : A.card ≤ beste c S b :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr
    (fun X hx => mem_powerset.mpr (h.ort X hx).2), h⟩)

theorem maximum (c : Finset (Fin d) → Fin k) (S : Finset (Fin d)) (b : Fin k) :
    ∃ A, Treffer c S b A ∧ A.card = beste c S b := by
  classical
  have ne : (S.powerset.powerset.filter (Treffer c S b)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ⟨by simp, by simp, by simp⟩⟩⟩
  obtain ⟨A, h, ha⟩ := exists_max_image _ card ne
  exact ⟨A, (mem_filter.mp h).2, le_antisymm (Treffer.le (mem_filter.mp h).2) (Finset.sup_le ha)⟩

noncomputable def masse (c : Finset (Fin d) → Fin k) (L : Finset (Fin k))
    (S : Finset (Fin d)) : ℕ := ∑ b ∈ L \ tot c L S, beste c S b

noncomputable def wert (c : Finset (Fin d) → Fin k) (L : Finset (Fin k))
    (S : Finset (Fin d)) : ℕ := masse c L S + 5 * (tot c L S).card

def Arm (K : ℕ) (c : Finset (Fin d) → Fin k) (L : Finset (Fin k))
    (U : Finset (Fin d)) : Prop := ∀ S ⊆ U, masse c L S ≤ K * S.card

theorem gemeinsam (dis : Disjoint X Y) (xs : X ⊆ S) (ys : Y ⊆ S) :
    beste c X b + beste c Y b ≤ beste c S b := by
  obtain ⟨F, f, cf⟩ := maximum c X b
  obtain ⟨G, g, cg⟩ := maximum c Y b
  have nein (T) (ht : T ∈ F) (U) (hu : U ∈ G) : ¬T ⊆ U ∧ ¬U ⊆ T := by
    have d := dis.mono (f.ort _ ht).2 (g.ort _ hu).2
    have ft := f.gross _ ht
    have gu := g.gross _ hu
    exact ⟨fun h => by have := card_eq_zero.mpr (disjoint_self.mp (d.mono_right h)); omega,
      fun h => by have := card_eq_zero.mpr (disjoint_self.mp (d.mono_left h)); omega⟩
  rw [← cf, ← cg, ← card_union_of_disjoint
    (disjoint_left.mpr fun T ht h => (nein T ht T h).1 (Subset.refl _))]
  apply Treffer.le
  constructor
  · intro T ht
    rcases mem_union.mp ht with h|h
    · exact ⟨(f.ort _ h).1, (f.ort _ h).2.trans xs⟩
    · exact ⟨(g.ort _ h).1, (g.ort _ h).2.trans ys⟩
  · intro T ht
    exact (mem_union.mp ht).elim (f.gross T) (g.gross T)
  · intro T ht U hu sub
    rcases mem_union.mp ht with a|a <;> rcases mem_union.mp hu with z|z
    · exact f.anti T a U z sub
    · exact ((nein T a U z).1 sub).elim
    · exact ((nein U z T a).2 sub).elim
    · exact g.anti T a U z sub

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem beste_le (lebt : b ∈ L \ tot c L S) : beste c S b ≤ 5 := by
  obtain ⟨A, h, e⟩ := maximum c S b
  exact e ▸ m.breite (mem_sdiff.mp lebt).1 (mem_sdiff.mp lebt).2 A h.ort h.anti

theorem teilwert (xs : X ⊆ S) :
    wert c L X ≤ (∑ b ∈ L \ tot c L S, beste c X b) + 5 * (tot c L S).card := by
  have h : L \ tot c L S ⊆ L \ tot c L X := sdiff_subset_sdiff (Subset.refl _) (tot_mono xs)
  have diff : (∑ b ∈ (L \ tot c L X) \ (L \ tot c L S), beste c X b) ≤
      ((L \ tot c L X) \ (L \ tot c L S)).card * 5 := by
    simpa using sum_le_sum (s := (L \ tot c L X) \ (L \ tot c L S))
      (fun b hb => m.beste_le (mem_sdiff.mp hb).1)
  have s (Z) : tot c L Z ⊆ L := sdiff_subset
  rw [card_sdiff_of_subset h, card_sdiff_of_subset (s X), card_sdiff_of_subset (s S)] at diff
  unfold wert masse
  rw [← sum_sdiff h]
  have := card_le_card (s X)
  have := card_le_card (s S)
  have := card_le_card (tot_mono (c := c) (L := L) xs)
  omega

theorem block (dis : Disjoint X Y) (xs : X ⊆ S) (ys : Y ⊆ S) :
    wert c L X + wert c L Y ≤ wert c L S + 5 * (tot c L S).card := by
  have a := m.teilwert xs
  have z := m.teilwert ys
  have h := sum_le_sum (s := L \ tot c L S) fun b _ => gemeinsam (b := b) (c := c) dis xs ys
  rw [sum_add_distrib] at h
  unfold wert masse at *
  omega

end Minimal
end ZL
