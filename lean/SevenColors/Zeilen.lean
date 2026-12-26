/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

/-! Weight certificates.  Seven colours: eleven of the twelve cases (the remaining one is in
Zeile5.lean), followed by seven certificates for smaller statements. -/

open Finset
namespace Kern

set_option maxRecDepth 4096

abbrev einheit := 10000

theorem p1 : pruef einheit 7 12 6 5 4 false false [0,0,6,0,3,2,3,1,4,2,0] = true := by decide +kernel
theorem p2 : pruef einheit 7 12 6 5 5 false false [0,4,6,1,4,2,6,4,5,4,0] = true := by decide +kernel
theorem p3 : pruef einheit 7 14 5 5 3 false false [0,2,16,0,9,6,9,6,9,0,16,2,0] = true := by
  decide +kernel
theorem p4 : pruef einheit 7 14 5 5 5 false false [0,1,1,1,1,1,1,1,1,1,1,1,0] = true := by
  decide +kernel
theorem p6 : pruef einheit 7 16 5 4 2 false false [0,0,14,0,7,5,7,7,8,5,8,1,13,3,0] = true := by
  decide +kernel
theorem p7 : pruef einheit 7 16 5 4 3 false true [0,0,24,0,12,8,12,4,17,13,15,11,0,66,0] = true := by
  decide +kernel
theorem p8 : pruef einheit 7 16 5 4 4 false true [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] = true := by
  decide +kernel
theorem p9 : pruef einheit 7 18 4 4 1 false false [0,1,11,0,6,4,6,6,6,6,6,4,6,0,11,1,0] = true := by
  decide +kernel
theorem p10 : pruef einheit 7 18 4 4 3 true true [0,11,1,2,4,3,3,2,2,2,3,3,4,2,1,11,0] = true := by
  decide +kernel
theorem p11 : pruef einheit 7 18 4 4 4 false false
    [0,26,26,18,20,12,16,23,24,23,16,12,20,18,26,26,0] = true := by decide +kernel
theorem p12 : pruef einheit 7 20 4 3 0 false false
    [0,0,7,4,4,5,5,6,6,7,7,6,6,4,6,1,7,6,0] = true := by decide +kernel

theorem zeile1 : Aus 7 12 6 5 4 := .frei einheit _ p1
theorem zeile2 : Aus 7 12 6 5 5 := .frei einheit _ p2
theorem zeile3 : Aus 7 14 5 5 3 := .frei einheit _ p3
theorem zeile4 : Aus 7 14 5 5 5 := .frei einheit _ p4
theorem zeile6 : Aus 7 16 5 4 2 := .frei einheit _ p6
theorem zeile7 (g : Stufe 7 14 4 5 3) : Aus 7 16 5 4 3 := .zeile einheit _ _ _ p7 (by simp) fun _ => g
theorem zeile8 (g : Stufe 7 14 4 5 4) : Aus 7 16 5 4 4 := .zeile einheit _ _ _ p8 (by simp) fun _ => g
theorem zeile9 : Aus 7 18 4 4 1 := .frei einheit _ p9
theorem zeile10 (g : Stufe 7 16 4 4 3) : Aus 7 18 4 4 3 :=
  .zeile einheit _ _ _ p10 (fun _ => g) fun _ => g
theorem zeile11 : Aus 7 18 4 4 4 := .frei einheit _ p11
theorem zeile12 : Aus 7 20 4 3 0 := .frei einheit _ p12

/-! Certificates for the smaller statements. -/

theorem basis1 : Aus 3 9 3 1 1 := .frei einheit [0,1,1,0,1,1,1,1] (by decide +kernel)
theorem basis2 : Aus 4 12 3 2 1 := .frei einheit [0,2,2,0,2,1,2,0,2,2,0] (by decide +kernel)
theorem basis3 : Aus 4 12 3 2 2 := .frei einheit [0,1,1,0,1,1,1,1,1,1,1] (by decide +kernel)
theorem basis4 : AusRand 3 11 3 1 1 3 :=
  .frei einheit [0,1,1,0,1,1,1,0,0,0] (by decide +kernel) (by decide)
theorem basis5 : Aus 5 15 4 1 0 := .frei einheit [0,0,14,0,7,5,7,7,8,8,2,10,9,8] (by decide +kernel)
theorem basis6 : Aus 5 15 4 1 1 := .frei einheit [0,4,7,1,5,4,5,5,6,6,7,7,6,6] (by decide +kernel)
theorem basis7 : AusRand 5 17 4 1 0 3 :=
  .frei einheit [0,0,4,2,2,3,3,3,3,4,3,4,4,0,0,0] (by decide +kernel) (by decide)

/-- A(3,3), as a test of the interface: three weak lower anchors, no actual hit
below them, on the full cube of dimension nine. -/
theorem a33 (c : Finset (Fin 9) → Fin 3) : ¬ Auf (fun _ => True) c univ univ ∅ := by
  intro h
  obtain ⟨e, _, _, st⟩ := h.intervall (n := 9) (P' := univ) (L' := univ) (H' := {c univ})
    (subset_univ ∅) (by simp) (subset_univ _) (subset_univ _) (fun _ _ _ => ⟨trivial, mem_univ _⟩)
    (fun t ht => .inl ht) (fun t ht => .inr ⟨univ, trivial, (mem_singleton.mp ht).symm, subset_univ _⟩)
  exact basis1 _ _ _ _ _ st (by simp) (by simp) (by simp) (by simp)

end Kern
