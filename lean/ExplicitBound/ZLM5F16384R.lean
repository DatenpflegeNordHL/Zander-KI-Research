/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G5.F16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 y0 y1 z0 z1 u v : ℕ}
    (_f0 : 6 ≤ 1 * y0 + (x0 + (x0 + (0))))
    (_f1 : 6 ≤ 2 * y1 + (x0 + (0)))
    (_a3_1 : x0 + (z0 + (z1 + (0))) ≤ u)
    (_a4_0 : y0 + (y1 + (z0 + (z1 + (0)))) ≤ v)
    (_d0 : 1 ≤ 1 * z0 + 0)
    (_d1 : 3 ≤ 1 * z1 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 12 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nny0 := Nat.zero_le y0
  have nny1 := Nat.zero_le y1
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  linarith

end ZL.Acht.Mehr.G5.F16384
