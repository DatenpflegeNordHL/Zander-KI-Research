/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLFolgen
import ExplicitBound.ZLGrossgrad

open Finset
namespace ZL.Zahl
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {U W : Finset (Fin d)} {x : Fin d} {a : Fin k}

theorem block16 : ∀ t, 16541 < t → t ≤ 75999 → Grossgrad klein 4112550 3562548 t := by
  intro t lo hi
  by_cases q0 : t ≤ 18548
  · exact ⟨16542, 18548, 8096, (91652767749/1000000000000), (25686033337/200000000000), by omega, by omega,
      by decide, ⟨t51, 1437967/10000, by decide +kernel⟩,
      ⟨t52, 1016796/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 51045
  · exact ⟨18549, 51045, 8094, (5388150451/62500000000), (120904097273/1000000000000), by omega, by omega,
      by decide, ⟨t51, 1522703/10000, by decide +kernel⟩,
      ⟨t52, 1076713/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨51046, 75999, 8062, (49768641369/1000000000000), (72386721753/1000000000000), by omega, by omega,
      by decide, ⟨t48, 2526014/10000, by decide +kernel⟩,
      ⟨t77, 1873342/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

end ZL.Zahl
