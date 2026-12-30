/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G0.F6144
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 z0 z1 z2 z3 z4 u v : ℕ}
    (_cx0 : x0 ≤ 2)
    (_f3 : 8 ≤ 4 * y3 + (x0 + (x1 + (x1 + (x3 + (x5 + (0)))))))
    (_f3_0_5 : 2 ≤ 1 * y3 + (x1 + (x1 + (x3 + (0)))))
    (_f4_1 : 1 ≤ 1 * y4 + (x4 + (0)))
    (_f4_4 : 1 ≤ 1 * y4 + (x1 + (0)))
    (_f6 : 2 ≤ 2 * y6 + (x3 + (0)))
    (_f9 : 4 ≤ 2 * y9 + (x5 + (0)))
    (_f10 : 8 ≤ 2 * y10 + (x5 + (x6 + (0))))
    (_f11 : 4 ≤ 2 * y11 + (x6 + (0)))
    (_a3_104 : x3 + (x5 + (x6 + (y0 + (y4 + (z0 + (z1 + (z2 + (z3 + (z4 + (0)))))))))) ≤ u)
    (_a3_114 : x1 + (x4 + (x5 + (x6 + (y0 + (y6 + (z0 + (z1 + (z2 + (z3 + (z4 + (0))))))))))) ≤ u)
    (_a3_122 : x1 + (x3 + (x4 + (x5 + (x6 + (y0 + (z0 + (z1 + (z2 + (z3 + (z4 + (0))))))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (z0 + (z1 + (z2 + (z3 + (z4 + (0))))))))))))))))) ≤ v)
    (_d0 : 1 ≤ 1 * z0 + 0)
    (_d1 : 2 ≤ 1 * z1 + 0)
    (_d2 : 1 ≤ 1 * z2 + 0)
    (_d3 : 2 ≤ 1 * z3 + 0)
    (_d4 : 1 ≤ 1 * z4 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 26 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx1 := Nat.zero_le x1
  have nnx3 := Nat.zero_le x3
  have nnx4 := Nat.zero_le x4
  have nnx5 := Nat.zero_le x5
  have nnx6 := Nat.zero_le x6
  have nny0 := Nat.zero_le y0
  have nny1 := Nat.zero_le y1
  have nny2 := Nat.zero_le y2
  have nny3 := Nat.zero_le y3
  have nny4 := Nat.zero_le y4
  have nny5 := Nat.zero_le y5
  have nny6 := Nat.zero_le y6
  have nny7 := Nat.zero_le y7
  have nny8 := Nat.zero_le y8
  have nny9 := Nat.zero_le y9
  have nny10 := Nat.zero_le y10
  have nny11 := Nat.zero_le y11
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  have nnz2 := Nat.zero_le z2
  have nnz3 := Nat.zero_le z3
  have nnz4 := Nat.zero_le z4
  by_cases h2 : x1 ≤ 0
  · linarith
  · have gth2 := Nat.succ_le_of_lt (not_le.mp h2)
    linarith

end ZL.Acht.Mehr.G0.F6144
