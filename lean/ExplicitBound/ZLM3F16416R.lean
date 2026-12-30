/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G3.F16416
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 u v : ℕ}
    (_f1 : 2 ≤ 2 * y1 + (x0 + (0)))
    (_f3 : 4 ≤ 2 * y3 + (x1 + (0)))
    (_f4 : 4 ≤ 2 * y4 + (x1 + (0)))
    (_a3_2 : x1 + (y1 + (z0 + (z1 + (z2 + (z3 + (z4 + (0))))))) ≤ u)
    (_a3_3 : x0 + (x1 + (z0 + (z1 + (z2 + (z3 + (z4 + (0))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (z0 + (z1 + (z2 + (z3 + (z4 + (0)))))))))) ≤ v)
    (_d0 : 2 ≤ 1 * z0 + 0)
    (_d1 : 1 ≤ 1 * z1 + 0)
    (_d2 : 2 ≤ 1 * z2 + 0)
    (_d3 : 1 ≤ 1 * z3 + 0)
    (_d4 : 1 ≤ 1 * z4 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 16 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx1 := Nat.zero_le x1
  have nny0 := Nat.zero_le y0
  have nny1 := Nat.zero_le y1
  have nny2 := Nat.zero_le y2
  have nny3 := Nat.zero_le y3
  have nny4 := Nat.zero_le y4
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  have nnz2 := Nat.zero_le z2
  have nnz3 := Nat.zero_le z3
  have nnz4 := Nat.zero_le z4
  linarith

end ZL.Acht.Mehr.G3.F16416
