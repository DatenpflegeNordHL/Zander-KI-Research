/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G3.F1040
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x2 x3 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 z0 z1 z2 z3 z4 z5 z6 u v : ℕ}
    (_f1 : 1 ≤ 1 * y1 + (x3 + (0)))
    (_f4 : 1 ≤ 1 * y4 + (x6 + (0)))
    (_f5 : 1 ≤ 1 * y5 + (x7 + (0)))
    (_f6 : 1 ≤ 1 * y6 + (x0 + (0)))
    (_f7 : 1 ≤ 1 * y7 + (x8 + (0)))
    (_f8 : 2 ≤ 2 * y8 + (x0 + (x9 + (0))))
    (_f10 : 2 ≤ 2 * y10 + (x2 + (x5 + (0))))
    (_f12 : 2 ≤ 2 * y12 + (x3 + (x7 + (0))))
    (_f14 : 2 ≤ 2 * y14 + (x8 + (x9 + (0))))
    (_a3_969 : x0 + (x3 + (x6 + (x7 + (x8 + (x9 + (y10 + (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + (z6 + (0)))))))))))))) ≤ u)
    (_a3_1005 : x0 + (x2 + (x3 + (x5 + (x6 + (x7 + (x8 + (x9 + (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + (z6 + (0))))))))))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (y12 + (y13 + (y14 + (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + (z6 + (0)))))))))))))))))))))) ≤ v)
    (_d0 : 1 ≤ 1 * z0 + 0)
    (_d1 : 1 ≤ 1 * z1 + 0)
    (_d2 : 1 ≤ 1 * z2 + 0)
    (_d3 : 1 ≤ 1 * z3 + 0)
    (_d4 : 1 ≤ 1 * z4 + 0)
    (_d5 : 1 ≤ 1 * z5 + 0)
    (_d6 : 1 ≤ 1 * z6 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 16 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx2 := Nat.zero_le x2
  have nnx3 := Nat.zero_le x3
  have nnx5 := Nat.zero_le x5
  have nnx6 := Nat.zero_le x6
  have nnx7 := Nat.zero_le x7
  have nnx8 := Nat.zero_le x8
  have nnx9 := Nat.zero_le x9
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
  have nny12 := Nat.zero_le y12
  have nny13 := Nat.zero_le y13
  have nny14 := Nat.zero_le y14
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  have nnz2 := Nat.zero_le z2
  have nnz3 := Nat.zero_le z3
  have nnz4 := Nat.zero_le z4
  have nnz5 := Nat.zero_le z5
  have nnz6 := Nat.zero_le z6
  linarith

end ZL.Acht.Mehr.G3.F1040
