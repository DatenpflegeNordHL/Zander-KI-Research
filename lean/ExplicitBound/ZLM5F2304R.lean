/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G5.F2304
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x1 x2 x3 x4 y0 y1 y2 y3 y4 y5 z0 z1 z2 u v : ℕ}
    (_f1 : 2 ≤ 1 * y1 + (x1 + (x1 + (x3 + (0)))))
    (_f2 : 4 ≤ 1 * y2 + (x2 + (x2 + (0))))
    (_f5 : 4 ≤ 2 * y5 + (x3 + (x4 + (x4 + (0)))))
    (_a3_30 : x1 + (x2 + (x3 + (x4 + (z0 + (z1 + (z2 + (0))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (z0 + (z1 + (z2 + (0))))))))) ≤ v)
    (_d0 : 2 ≤ 1 * z0 + 0)
    (_d1 : 1 ≤ 1 * z1 + 0)
    (_d2 : 2 ≤ 1 * z2 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 12 ≤ u+v := by
  have nnx1 := Nat.zero_le x1
  have nnx2 := Nat.zero_le x2
  have nnx3 := Nat.zero_le x3
  have nnx4 := Nat.zero_le x4
  have nny0 := Nat.zero_le y0
  have nny1 := Nat.zero_le y1
  have nny2 := Nat.zero_le y2
  have nny3 := Nat.zero_le y3
  have nny4 := Nat.zero_le y4
  have nny5 := Nat.zero_le y5
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  have nnz2 := Nat.zero_le z2
  linarith

end ZL.Acht.Mehr.G5.F2304
