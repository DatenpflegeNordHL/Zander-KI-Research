/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Fuenf

/-! Six colours: weight certificates and the descent between dimensions. -/

namespace Kern

theorem sechs_z1 : Aus 6 12 5 4 3 :=
  .frei 10000 [0,1,3,0,2,1,2,0,3,1,0] (by decide +kernel)
theorem sechs_z2 : Aus 6 12 5 4 4 :=
  .frei 10000 [0,3,2,2,2,2,3,3,3,2,0] (by decide +kernel)
theorem sechs_z3 : Aus 6 14 5 3 2 :=
  .frei 10000 [0,1,3,0,2,1,2,2,2,1,3,2,0] (by decide +kernel)
theorem sechs_z4 : Aus 6 14 5 3 3 :=
  .frei 10000 [0,1,3,1,2,2,2,1,2,3,2,3,0] (by decide +kernel)
theorem sechs_z5 : Aus 6 14 4 4 2 :=
  .frei 10000 [0,1,5,0,3,2,3,2,3,0,5,1,0] (by decide +kernel)
theorem sechs_z6 (g₁ : Stufe 6 12 4 4 3) (g₂ : Stufe 6 12 4 4 3) :
    Aus 6 14 4 4 3 :=
  .zeile 10000 true true [0,3,2,1,2,1,2,1,2,1,2,3,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem sechs_z7 : Aus 6 14 4 4 4 :=
  .frei 10000 [0,3,3,3,2,1,2,1,3,3,3,2,0] (by decide +kernel)
theorem sechs_z8 : Aus 6 16 5 2 1 :=
  .frei 10000 [0,0,2,3,1,3,2,3,3,3,3,2,3,3,0] (by decide +kernel)
theorem sechs_z9 : Aus 6 16 5 2 2 :=
  .frei 10000 [0,1,3,2,2,2,3,3,3,3,3,3,3,3,3] (by decide +kernel)
theorem sechs_z10 : Aus 6 16 4 3 1 :=
  .frei 10000 [0,0,6,0,3,2,3,3,3,3,3,1,5,2,0] (by decide +kernel)
theorem sechs_z11 (g₁ : Stufe 6 14 4 3 2) (g₂ : Stufe 6 14 3 4 2) :
    Aus 6 16 4 3 2 :=
  .zeile 10000 true true [0,0,6,0,3,2,3,2,3,3,3,2,0,9,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem sechs_z12 : Aus 6 16 4 3 3 :=
  .frei 10000 [0,10,8,6,8,9,10,11,7,7,9,7,11,11,7] (by decide +kernel)
theorem sechs_z13 : Aus 6 18 4 2 0 :=
  .frei 10000 [0,0,6,2,3,3,4,4,4,5,5,4,5,1,6,6,0] (by decide +kernel)
theorem sechs_z14 (g₁ : Stufe 6 16 4 2 1) (g₂ : Stufe 6 16 2 4 1) :
    Aus 6 18 4 2 1 :=
  .zeile 10000 true true [0,0,6,0,3,2,3,3,3,3,4,2,4,1,4,6,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem sechs_z15 : Aus 6 18 4 2 2 :=
  .frei 10000 [0,6,6,1,5,4,5,6,6,5,4,5,4,6,6,5,5] (by decide +kernel)
theorem sechs_z16 : Aus 6 18 3 3 0 :=
  .frei 10000 [0,1,5,0,3,2,3,3,3,3,3,2,3,0,5,1,0] (by decide +kernel)
theorem sechs_z17 (g₁ : Stufe 6 16 3 3 2) (g₂ : Stufe 6 16 3 3 2) :
    Aus 6 18 3 3 2 :=
  .zeile 10000 true true [0,6,0,1,1,1,1,0,1,0,1,1,1,1,0,6,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem sechs_z18 : Aus 6 18 3 3 3 :=
  .frei 10000 [2,3,2,3,2,3,2,3,2,3,2,3,2,3,2,3,2] (by decide +kernel)

theorem sechs12 (s : ℕ) : Aus 6 12 5 4 s := by
  rcases (by omega : s < 3 ∨ s = 3 ∨ s = 4 ∨ 4 < s) with a | rfl | rfl | a
  · exact .leer (by omega)
  · exact sechs_z1
  · exact sechs_z2
  · exact .leer (by omega)

theorem sechs14 (s : ℕ) : Aus 6 14 5 3 s := by
  rcases (by omega : s < 2 ∨ s = 2 ∨ s = 3 ∨ 3 < s) with a | rfl | rfl | a
  · exact .leer (by omega)
  · exact sechs_z3
  · exact sechs_z4
  · exact .leer (by omega)

theorem sechs14m (s : ℕ) : Aus 6 14 4 4 s := by
  rcases (by omega : s < 2 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 4 < s) with a | rfl | rfl | rfl | a
  · exact .leer (by omega)
  · exact sechs_z5
  · exact sechs_z6 (.alle sechs12) (.alle sechs12)
  · exact sechs_z7
  · exact .leer (by omega)

theorem sechs16b (s : ℕ) : Aus 6 16 5 2 s := by
  rcases (by omega : s < 1 ∨ s = 1 ∨ s = 2 ∨ 2 < s) with a | rfl | rfl | a
  · exact .leer (by omega)
  · exact sechs_z8
  · exact sechs_z9
  · exact .leer (by omega)

theorem sechs16 (s : ℕ) : Aus 6 16 4 3 s := by
  rcases (by omega : s < 1 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 3 < s) with a | rfl | rfl | rfl | a
  · exact .leer (by omega)
  · exact sechs_z10
  · exact sechs_z11 (.alle sechs14) (.alle sechs14m)
  · exact sechs_z12
  · exact .leer (by omega)

theorem sechs18 (s : ℕ) : Aus 6 18 4 2 s := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ 2 < s) with rfl | rfl | rfl | a
  · exact sechs_z13
  · exact sechs_z14 (.alle sechs16b) (.alle fun s => (sechs16 s).dual)
  · exact sechs_z15
  · exact .leer (by omega)

/-- Overlap one is treated separately, see `sechs18voll` in Gemeinsam.lean. -/
theorem sechs18m (s : ℕ) (ne : s ≠ 1) : Aus 6 18 3 3 s := by
  rcases (by omega : s = 0 ∨ s = 2 ∨ s = 3 ∨ 3 < s) with rfl | rfl | rfl | a
  · exact sechs_z16
  · exact sechs_z17 (.alle sechs16) (.alle sechs16)
  · exact sechs_z18
  · exact .leer (by omega)

end Kern
