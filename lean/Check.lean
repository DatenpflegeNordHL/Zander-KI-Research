/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Check
import ExactValues
import ExplicitBound
import LargeValues

/-! The build fails if `large_values`, `exact_values` or `explicit_bound` no longer agrees with the
statement below, or if a proof uses anything beyond the three standard axioms.
`FixedGap/Check.lean` does the same for the theorem with the bound 4k + C and for the order on
`D j`. -/

example : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 5 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} (4 * k) ∧
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 6 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} (4 * k) :=
  LargeValues.large_values

/-- info: 'LargeValues.large_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LargeValues.large_values

example (k : ℕ) (one : 1 ≤ k) (le : k ≤ 10) :
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 5 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} (4 * k) ∧
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 6 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} (4 * k) :=
  ExactValues.exact_values k one le

/-- info: 'ExactValues.exact_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ExactValues.exact_values

example (k : ℕ) (one : 1 ≤ k) : ∃ a b : ℕ,
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 5 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} a ∧
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 6 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} b ∧
    4 * k ≤ a ∧ a ≤ b ∧ b ≤ 4 * k + 999430 :=
  ExplicitBound.explicit_bound k one

/-- info: 'ExplicitBound.explicit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ExplicitBound.explicit_bound
