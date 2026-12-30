/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8l
import TenColors.Zwei8f

namespace Kern

/-- **P(8,4)** for every overlap of the two anchor lists.  Only `s = 1` uses `Lokal17`. -/
theorem acht22 (lokal : Lokal17) (s : ℕ) : Aus 8 22 4 4 s := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 4 < s) with
    rfl | rfl | rfl | rfl | rfl | b
  · exact acht22_null
  · exact acht22_eins lokal
  · exact acht22_zwei
  · exact acht22_drei
  · exact acht22_vier
  · exact .leer (by omega)

/-- Both values are `4k` for every `k ≤ 8`, if the local system on 17 points is excluded. -/
theorem bis_acht (lokal : Lokal17) : ∀ k ≤ 8,
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  intro k le
  rcases (by omega : k ≤ 6 ∨ k = 7 ∨ k = 8) with a | rfl | rfl
  · exact bis_sechs k a
  · exact sieben_bedingt lokal.lokal25
  · exact acht_bedingt (lokal.lokalB (by omega)) (acht22 lokal)

/-- The formula for all `k` from `Lokal17` and P(k,4) for `k = q+3 ≥ 9`. -/
theorem formel_neun (lokal : Lokal17) (h : ∀ q, 6 ≤ q → ∀ s, Aus (q+3) (4*q+2) 4 4 s) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel_vier (lokal.lokalB (by omega)) (fun q five => by
    rcases (by omega : q = 5 ∨ 6 ≤ q) with rfl | six
    · exact acht22 lokal
    · exact h q six) k

end Kern
