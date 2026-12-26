/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Main

/-! The build fails if the order on `D j` or one of the two theorems no longer agrees with the
statements below, or if a proof uses anything beyond the three standard axioms. -/

example {j : ℕ} (a b : Gutachten.D j) : a ≤ b ↔ a = .bot ∨ b = .top ∨ a = b := Iff.rfl

example {j : ℕ} (a : Gutachten.D j) : a = .bot ∨ a = .top ∨ ∃ i : Fin j, a = .mid i := by
  cases a <;> simp

example (j : ℕ) : Fintype.card (Gutachten.D j) = j + 2 := Gutachten.D.card

example : ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ a b : ℕ,
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 5 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} a ∧
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 6 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} b ∧
    4 * k ≤ a ∧ a ≤ b ∧ b ≤ 4 * k + B := Gutachten.hauptsatz

example {j : ℕ} (hj : j = 5 ∨ j = 6) :
    ∃! r : ℕ → ℕ, (∀ k, IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D j ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} (r k)) ∧
      Filter.Tendsto (fun k => (r k : ℝ) / k) Filter.atTop (nhds 4) := Gutachten.grenzwert hj

/-- info: 'Gutachten.hauptsatz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gutachten.hauptsatz

/-- info: 'Gutachten.grenzwert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gutachten.grenzwert
