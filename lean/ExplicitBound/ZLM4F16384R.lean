/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G4.F16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 y0 y1 y2 y3 z0 z1 u v : ℕ}
    (_f0 : 2 ≤ 1 * y0 + (x0 + (0)))
    (_f1 : 5 ≤ 5 * y1 + (x0 + (x1 + (x2 + (0)))))
    (_f2 : 8 ≤ 4 * y2 + (x0 + (x1 + (x1 + (x2 + (0))))))
    (_f3 : 6 ≤ 2 * y3 + (x2 + (0)))
    (_a3_0 : y0 + (y1 + (y2 + (y3 + (z0 + (z1 + (0)))))) ≤ u)
    (_a3_7 : x0 + (x1 + (x2 + (z0 + (0)))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (z0 + (z1 + (0)))))) ≤ v)
    (_d0 : 3 ≤ 1 * z0 + 0)
    (_d1 : 1 ≤ 1 * z1 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 12 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx1 := Nat.zero_le x1
  have nnx2 := Nat.zero_le x2
  have nny0 := Nat.zero_le y0
  have nny1 := Nat.zero_le y1
  have nny2 := Nat.zero_le y2
  have nny3 := Nat.zero_le y3
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  linarith

end ZL.Acht.Mehr.G4.F16384
