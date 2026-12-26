/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

/-! Five colours: weight certificates and the descent between dimensions. -/

namespace Kern

theorem fuenf_z1 : Aus 5 12 4 3 2 :=
  .frei 10000 [0,1,3,1,2,2,2,1,2,3,0] (by decide +kernel)
theorem fuenf_z2 : Aus 5 12 4 3 3 :=
  .frei 10000 [0,3,2,2,2,2,3,3,3,2,0] (by decide +kernel)
theorem fuenf_z3 : Aus 5 14 4 2 1 :=
  .frei 10000 [0,1,3,0,2,1,2,2,2,1,3,2,0] (by decide +kernel)
theorem fuenf_z4 : Aus 5 14 4 2 2 :=
  .frei 10000 [0,2,3,2,2,3,3,3,3,3,3,3,3] (by decide +kernel)
theorem fuenf_z5 (g₁ : Stufe 5 12 3 3 1) (g₂ : Stufe 5 12 3 3 1) :
    Aus 5 14 3 3 1 :=
  .zeile 10000 true true [0,1,5,0,3,2,3,2,3,0,5,1,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem fuenf_z6 (g₁ : Stufe 5 12 3 3 2) (g₂ : Stufe 5 12 3 3 2) :
    Aus 5 14 3 3 2 :=
  .zeile 10000 true true [0,3,2,1,2,1,2,1,2,1,2,3,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem fuenf_z7 (g₁ : Stufe 5 12 3 3 3) (g₂ : Stufe 5 12 3 3 3) :
    Aus 5 14 3 3 3 :=
  .zeile 10000 true true [0,3,0,0,0,0,0,0,0,0,0,3,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem fuenf_z8 (g₁ : Stufe 5 14 3 2 0) (g₂ : Stufe 5 14 2 3 0) :
    Aus 5 16 3 2 0 :=
  .zeile 10000 true true [0,0,6,0,3,2,3,3,3,3,2,1,2,5,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem fuenf_z9 (g₁ : Stufe 5 14 3 2 1) (g₂ : Stufe 5 14 2 3 1) :
    Aus 5 16 3 2 1 :=
  .zeile 10000 true true [0,0,4,1,2,2,2,2,3,2,3,1,2,6,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem fuenf_z10 (g₁ : Stufe 5 14 3 2 2) (g₂ : Stufe 5 14 2 3 2) :
    Aus 5 16 3 2 2 :=
  .zeile 10000 true true [0,0,0,0,0,0,0,0,0,0,0,0,0,3,3]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem fuenf_z11 (g₁ : Stufe 5 16 2 2 1) (g₂ : Stufe 5 16 2 2 1) :
    Aus 5 18 2 2 1 :=
  .zeile 10000 true true [0,6,0,1,1,1,1,0,1,0,1,1,1,1,0,6,0]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂
theorem fuenf_z12 (g₁ : Stufe 5 16 2 2 2) (g₂ : Stufe 5 16 2 2 2) :
    Aus 5 18 2 2 2 :=
  .zeile 10000 true true [3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3]
    (by decide +kernel) (fun _ => g₁) fun _ => g₂

/-- Both exclusions of a guard from a statement for every overlap. -/
theorem Stufe.alle {p d l h s : ℕ} (a : ∀ s, Aus p d (l+1) h s) : Stufe p d l h s :=
  ⟨fun _ => a _, fun _ => a _⟩

theorem fuenf12 (s : ℕ) : Aus 5 12 4 3 s := by
  rcases (by omega : s < 2 ∨ s = 2 ∨ s = 3 ∨ 3 < s) with a | rfl | rfl | a
  · exact .leer (by omega)
  · exact fuenf_z1
  · exact fuenf_z2
  · exact .leer (by omega)

theorem fuenf14 (s : ℕ) : Aus 5 14 4 2 s := by
  rcases (by omega : s < 1 ∨ s = 1 ∨ s = 2 ∨ 2 < s) with a | rfl | rfl | a
  · exact .leer (by omega)
  · exact fuenf_z3
  · exact fuenf_z4
  · exact .leer (by omega)

theorem fuenf14m (s : ℕ) : Aus 5 14 3 3 s := by
  rcases (by omega : s < 1 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 3 < s) with a | rfl | rfl | rfl | a
  · exact .leer (by omega)
  · exact fuenf_z5 (.alle fuenf12) (.alle fuenf12)
  · exact fuenf_z6 (.alle fuenf12) (.alle fuenf12)
  · exact fuenf_z7 (.alle fuenf12) (.alle fuenf12)
  · exact .leer (by omega)

theorem fuenf16 (s : ℕ) : Aus 5 16 3 2 s := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ 2 < s) with rfl | rfl | rfl | a
  · exact fuenf_z8 (.alle fuenf14) (.alle fuenf14m)
  · exact fuenf_z9 (.alle fuenf14) (.alle fuenf14m)
  · exact fuenf_z10 (.alle fuenf14) (.alle fuenf14m)
  · exact .leer (by omega)

/-- Overlap zero needs the majority argument , see `fuenf18voll` in Anker52.lean. -/
theorem fuenf18 (s : ℕ) (pos : 0 < s) : Aus 5 18 2 2 s := by
  rcases (by omega : s < 1 ∨ s = 1 ∨ s = 2 ∨ 2 < s) with a | rfl | rfl | a
  · exact .leer (by omega)
  · exact fuenf_z11 (.alle fuenf16) (.alle fuenf16)
  · exact fuenf_z12 (.alle fuenf16) (.alle fuenf16)
  · exact .leer (by omega)

end Kern
