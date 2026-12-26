/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Main
import LargeK.StepFirst
import LargeK.StepSecond
import LargeK.Selection
import LargeK.Assembly

/-! The exact value for all sufficiently large numbers of colors, stated with the same poset `D j`
and the same notion of a monochromatic induced copy as the theorem in `FixedGap/Main.lean`. -/

namespace LargeValues

/-- **There is a number K with Rₖ(D₅) = Rₖ(D₆) = 4k for all k ≥ K.** -/
theorem large_values : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 5 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} (4 * k) ∧
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 6 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} (4 * k) := by
  obtain ⟨K, h⟩ := Gross.gross Gross.schrittHalb Gross.schrittZwei Gross.abschluss Gross.auslese
  refine ⟨K, fun k hk => ?_⟩
  have five := Gutachten.ramsey_fuenf k
  have six := Gutachten.ramsey_sechs k
  rw [(h k hk).1] at five
  rw [(h k hk).2] at six
  exact ⟨five, six⟩

end LargeValues
