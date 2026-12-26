/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Sieben
import SevenColors.Schluss7

/-! The values up to six colours, and the value 28 for seven colours.

`sieben_bedingt` has the single hypothesis `Lokal25`, a finite exclusion that is not proved in
this module. -/

namespace Kern

/-- Up to six colours without any hypothesis. -/
theorem bis_sechs (k : ℕ) (le : k ≤ 6) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  have up := (voll_bis 6 (fun q a b => by
    obtain rfl : q = 4 := by omega
    exact anker62) k le).raute
  exact ⟨kleinste up (by omega) (by omega), kleinste up (by omega) (by omega)⟩

/-- **Seven colours under the local exclusion on 25 points.** -/
theorem sieben_bedingt (lokal : Lokal25) :
    IsLeast (dimensionen 7 5) 28 ∧ IsLeast (dimensionen 7 6) 28 :=
  sieben_genau (anker72 lokal) anker62

end Kern
