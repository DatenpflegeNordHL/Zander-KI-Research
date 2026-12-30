/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G3.F2336
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x1 x2 x4 x5 y0 y1 y2 y3 y4 y5 y6 y7 y8 z0 z1 z2 z3 u v : ℕ}
    (_f4 : 4 ≤ 1 * y4 + (x2 + (x2 + (0))))
    (_f7 : 2 ≤ 2 * y7 + (x4 + (0)))
    (_f8 : 4 ≤ 2 * y8 + (x4 + (x5 + (x5 + (0)))))
    (_a3_54 : x1 + (x2 + (x4 + (x5 + (y0 + (y1 + (z0 + (z1 + (z2 + (z3 + (0)))))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (z0 + (z1 + (z2 + (z3 + (0))))))))))))) ≤ v)
    (_d0 : 1 ≤ 1 * z0 + 0)
    (_d1 : 2 ≤ 1 * z1 + 0)
    (_d2 : 1 ≤ 1 * z2 + 0)
    (_d3 : 2 ≤ 1 * z3 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 16 ≤ u+v := by
  have nnx1 := Nat.zero_le x1
  have nnx2 := Nat.zero_le x2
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
  have nnz3 := Nat.zero_le z3
  linarith

end ZL.Acht.Mehr.G3.F2336
