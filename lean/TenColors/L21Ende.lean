/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNAcht
import TenColors.ZNFeldZehn
import TenColors.L21Dicht
import TenColors.L21Eng

namespace Kern.ZN

theorem lokal21 : Lokal21 := by
  rintro ⟨f, E, h⟩
  obtain ⟨_, d⟩ := L21.dicht h
  exact d.ende d.eng

/-- **R₉(D₅) = R₉(D₆) = 36**, without hypothesis. -/
theorem neun_fertig : IsLeast (dimensionen 9 5) 36 ∧ IsLeast (dimensionen 9 6) 36 :=
  neun_aus_lokal21 lokal21

theorem bis_neun (k : ℕ) (le : k ≤ 9) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  rcases (by omega : k ≤ 8 ∨ k = 9) with a | rfl
  · exact bis_acht k a
  · exact neun_fertig

theorem zehn_aus_vier (a : Aus 10 14 8 8 7) (b : Innen 10 26 5 2)
    (c : Innen 10 30 4 0) (d : Innen 10 30 4 1) :
    IsLeast (dimensionen 10 5) 40 ∧ IsLeast (dimensionen 10 6) 40 :=
  (zehn_aus_lokal21 lokal21 a b c d).2.2

end Kern.ZN
