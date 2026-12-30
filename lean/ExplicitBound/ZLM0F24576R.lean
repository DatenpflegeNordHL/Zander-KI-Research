/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G0.F24576
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 y6 y7 y8 z0 z1 z2 u v : ℕ}
    (_f2 : 5 ≤ 5 * y2 + (x0 + (x3 + (0))))
    (_f3_0 : 8 ≤ 4 * y3 + (x1 + (x1 + (x2 + (x2 + (x4 + (x5 + (x5 + (0)))))))))
    (_f4_0 : 6 ≤ 3 * y4 + (x2 + (x2 + (x4 + (0)))))
    (_f5 : 4 ≤ 4 * y5 + (x1 + (x2 + (x5 + (0)))))
    (_f5_5 : 1 ≤ 1 * y5 + (x1 + (x2 + (0))))
    (_f8 : 12 ≤ 2 * y8 + (x4 + (x5 + (x5 + (0)))))
    (_f8_5 : 6 ≤ 1 * y8 + (x4 + (0)))
    (_a3_52 : x2 + (x4 + (x5 + (y0 + (y2 + (z0 + (z1 + (z2 + (0)))))))) ≤ u)
    (_a3_63 : x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (z2 + (0))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (z0 + (z1 + (z2 + (0)))))))))))) ≤ v)
    (_d0 : 2 ≤ 1 * z0 + 0)
    (_d1 : 3 ≤ 1 * z1 + 0)
    (_d2 : 3 ≤ 1 * z2 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 26 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx1 := Nat.zero_le x1
  have nnx2 := Nat.zero_le x2
  have nnx3 := Nat.zero_le x3
  have nnx4 := Nat.zero_le x4
  have nnx5 := Nat.zero_le x5
  have nny0 := Nat.zero_le y0
  have nny1 := Nat.zero_le y1
  have nny2 := Nat.zero_le y2
  have nny3 := Nat.zero_le y3
  have nny4 := Nat.zero_le y4
  have nny5 := Nat.zero_le y5
  have nny6 := Nat.zero_le y6
  have nny7 := Nat.zero_le y7
  have nny8 := Nat.zero_le y8
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  have nnz2 := Nat.zero_le z2
  linarith

end ZL.Acht.Mehr.G0.F24576
