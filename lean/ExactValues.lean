/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Main
import SevenColors.DrittBaum
import SevenColors.DrittSchluss
import SevenColors.Formel

/-! The exact values for at most seven colors, stated with the same poset `D j` and the same
notion of a monochromatic induced copy as the main theorem in `FixedGap/Main.lean`. -/

namespace ExactValues
open Finset Kern

/-- Both notions of a copy agree. -/
theorem forces_iff (j n k : ℕ) (hj : 1 ≤ j) :
    Gutachten.Erzwingt j n k ↔ n ∈ dimensionen k j := by
  classical
  have key (c : Finset (Fin n) → Fin k) : Gutachten.Kopie j c ↔ Raute j c :=
    Gutachten.kopie_iff_raute hj c
  constructor
  · intro h c
    exact (einfarbig_iff c).mpr ((key _).mp (h fun X => c ↑X))
  · intro h c
    refine (key c).mpr ?_
    have := (einfarbig_iff fun S : Set (Fin n) => c S.toFinset).mp (h _)
    simpa using this

/-- No coloring of the sets of 24 points obeys the local rules. -/
theorem local_exclusion : LokalB 24 := Dritt.lokalB_24_von Elfer.nicht_elf

theorem seven_or_fewer (k : ℕ) (le : k ≤ 7) :
    IsLeast (dimensionen k 5) (4 * k) ∧ IsLeast (dimensionen k 6) (4 * k) := by
  rcases (by omega : k ≤ 6 ∨ k = 7) with a | rfl
  · exact bis_sechs k a
  · exact sieben_bedingt (lokalB_25.mp (local_exclusion.mono (by omega))).lokal25

/-- **Rₖ(D₅) = Rₖ(D₆) = 4k for 1 ≤ k ≤ 7.** -/
theorem exact_values (k : ℕ) (_ : 1 ≤ k) (le : k ≤ 7) :
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 5 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} (4 * k) ∧
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : Gutachten.D 6 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} (4 * k) := by
  have eq (j : ℕ) (hj : 1 ≤ j) : {n | Gutachten.Erzwingt j n k} = dimensionen k j :=
    Set.ext fun n => forces_iff j n k hj
  have h := seven_or_fewer k le
  rw [← eq 5 (by omega), ← eq 6 (by omega)] at h
  exact h

end ExactValues
