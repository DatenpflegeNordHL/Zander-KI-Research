/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G1.F16640
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x2 x3 x4 x6 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 z0 z1 z2 z3 z4 z5 u v : ℕ}
    (_cx0 : x0 ≤ 1)
    (_f3 : 1 ≤ 1 * y3 + (x2 + (x6 + (0))))
    (_f5 : 2 ≤ 1 * y5 + (x4 + (0)))
    (_f7 : 4 ≤ 4 * y7 + (x0 + (x2 + (x3 + (x8 + (0))))))
    (_f9 : 4 ≤ 2 * y9 + (x3 + (x4 + (0))))
    (_f12 : 2 ≤ 2 * y12 + (x6 + (x9 + (0))))
    (_f13 : 2 ≤ 2 * y13 + (x8 + (x9 + (0))))
    (_a3_592 : x4 + (x6 + (x9 + (y1 + (y4 + (y7 + (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + (0)))))))))))) ≤ u)
    (_a3_860 : x2 + (x3 + (x4 + (x6 + (x8 + (x9 + (y1 + (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + (0))))))))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (y12 + (y13 + (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + (0)))))))))))))))))))) ≤ v)
    (_d0 : 1 ≤ 1 * z0 + 0)
    (_d1 : 2 ≤ 1 * z1 + 0)
    (_d2 : 1 ≤ 1 * z2 + 0)
    (_d3 : 1 ≤ 1 * z3 + 0)
    (_d4 : 1 ≤ 1 * z4 + 0)
    (_d5 : 2 ≤ 1 * z5 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 21 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx2 := Nat.zero_le x2
  have nnx3 := Nat.zero_le x3
  have nnx4 := Nat.zero_le x4
  have nnx6 := Nat.zero_le x6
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
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  have nnz2 := Nat.zero_le z2
  have nnz3 := Nat.zero_le z3
  have nnz4 := Nat.zero_le z4
  have nnz5 := Nat.zero_le z5
  linarith

end ZL.Acht.Mehr.G1.F16640
