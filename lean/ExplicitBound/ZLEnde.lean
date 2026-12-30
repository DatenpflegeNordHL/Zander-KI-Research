/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLVorratZahl
import ExplicitBound.ZLAusKlein
import ExplicitBound.ZLAusGross

namespace ZL
open Abstand

theorem stufeDrei : ∀ k, 1 ≤ k → R 5 k ≤ R 6 k ∧ R 6 k ≤ 4 * k + 999430 := by
  apply ausMinimal
  intro d k c P L m
  rcases m.vorrat_zahl with ⟨U,arm,gross⟩ | ⟨U,arm,gross⟩
  · exact Zahl.ausGross m arm gross
  · exact Zahl.ausKlein m arm gross

theorem zahl_sechs : ∀ k, 1 ≤ k → R 6 k ≤ 4 * k + 999430 :=
  fun k hk => (stufeDrei k hk).2

theorem zahl_fuenf : ∀ k, 1 ≤ k → R 5 k ≤ 4 * k + 999430 :=
  fun k hk => (stufeDrei k hk).1.trans (zahl_sechs k hk)

end ZL
