/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Main
import ExplicitBound.ZLEnde

/-! An explicit constant in the bound 4k + C, stated with the same poset `D j` and the same notion
of a monochromatic induced copy as the theorem in `FixedGap/Main.lean`. -/

namespace ExplicitBound

/-- **4k ≤ Rₖ(D₅) ≤ Rₖ(D₆) ≤ 4k + 999430 for all k ≥ 1.** -/
theorem explicit_bound (k : ℕ) (one : 1 ≤ k) : ∃ a b : ℕ,
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 5 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} a ∧
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 6 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} b ∧
    4 * k ≤ a ∧ a ≤ b ∧ b ≤ 4 * k + 999430 := by
  obtain ⟨_, h⟩ := Abstand.festerAbstand
  exact ⟨_, _, Gutachten.ramsey_fuenf k, Gutachten.ramsey_sechs k, (h k one).1,
    (ZL.stufeDrei k one).1, (ZL.stufeDrei k one).2⟩

end ExplicitBound
