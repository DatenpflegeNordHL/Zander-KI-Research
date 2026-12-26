/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Zeile5

/-! The descent between dimensions for seven colours, without further hypotheses.
The overlaps (18,4,4,2) and (20,4,3,s) with s = 1, 2, 3 are treated in Rest7.lean. -/

namespace Kern

/-- Dimension 12, six lower and five upper anchors, every overlap. -/
theorem sieben12 (s : ℕ) : Aus 7 12 6 5 s := by
  rcases (by omega : s < 4 ∨ s = 4 ∨ s = 5 ∨ 5 < s) with a | rfl | rfl | a
  · exact .leer (by omega)
  · exact zeile1
  · exact zeile2
  · exact .leer (by omega)

theorem sieben14 (s : ℕ) : Aus 7 14 5 5 s := by
  rcases (by omega : s < 3 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ 5 < s) with a | rfl | rfl | rfl | a
  · exact .leer (by omega)
  · exact zeile3
  · exact zeile5
  · exact zeile4
  · exact .leer (by omega)

theorem sieben16 (s : ℕ) : Aus 7 16 5 4 s := by
  rcases (by omega : s < 2 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 4 < s) with a | rfl | rfl | rfl | a
  · exact .leer (by omega)
  · exact zeile6
  · exact zeile7 ⟨fun _ => sieben14 4, fun _ => sieben14 3⟩
  · exact zeile8 ⟨fun _ => sieben14 5, fun _ => sieben14 4⟩
  · exact .leer (by omega)

theorem sieben18 (s : ℕ) (ne : s ≠ 2) : Aus 7 18 4 4 s := by
  rcases (by omega : s < 1 ∨ s = 1 ∨ s = 3 ∨ s = 4 ∨ 4 < s) with a | rfl | rfl | rfl | a
  · exact .leer (by omega)
  · exact zeile9
  · exact zeile10 ⟨fun _ => sieben16 4, fun _ => sieben16 3⟩
  · exact zeile11
  · exact .leer (by omega)

theorem sieben20 : Aus 7 20 4 3 0 := zeile12

end Kern
