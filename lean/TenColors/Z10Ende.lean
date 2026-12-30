/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Null
import TenColors.Z10EinsZwei
import TenColors.Z10DreiOben

namespace Kern.ZN

/-- **R₁₀(D₅) = R₁₀(D₆) = 40**, without hypothesis. -/
theorem zehn_fertig :
    IsLeast (Kern.dimensionen 10 5) 40 ∧ IsLeast (Kern.dimensionen 10 6) 40 := by
  apply zehn (q9_von_p94 Z10.p94)
  intro s
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 3 < s) with
      rfl | rfl | rfl | rfl | large
  · exact Z10.null_oben
  · exact Z10.eins_oben
  · exact Z10.zwei_oben
  · exact Z10.drei_oben
  exact .leer (by omega)

theorem bis_zehn (k : ℕ) (le : k ≤ 10) :
    IsLeast (Kern.dimensionen k 5) (4 * k) ∧ IsLeast (Kern.dimensionen k 6) (4 * k) := by
  rcases (by omega : k ≤ 9 ∨ k = 10) with h | rfl
  · exact bis_neun k h
  · exact zehn_fertig

end Kern.ZN
