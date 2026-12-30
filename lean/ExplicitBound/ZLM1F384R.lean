/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G1.F384
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x3 x5 x6 x7 x8 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 z0 z1 z2 z3 z4 u v : ℕ}
    (_cx0 : x0 ≤ 2)
    (_cx6 : x6 ≤ 1)
    (_cx8 : x8 ≤ 2)
    (_f4 : 4 ≤ 1 * y4 + (x3 + (0)))
    (_f7 : 8 ≤ 4 * y7 + (x0 + (x1 + (x1 + (x3 + (x7 + (0)))))))
    (_f10 : 4 ≤ 2 * y10 + (x5 + (x5 + (x7 + (0)))))
    (_f11 : 4 ≤ 4 * y11 + (x6 + (x7 + (x8 + (0)))))
    (_a3_170 : x1 + (x3 + (x5 + (x7 + (y0 + (y6 + (z0 + (z1 + (z2 + (z3 + (z4 + (0))))))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (z0 + (z1 + (z2 + (z3 + (z4 + (0))))))))))))))))) ≤ v)
    (_d0 : 2 ≤ 1 * z0 + 0)
    (_d1 : 2 ≤ 1 * z1 + 0)
    (_d2 : 1 ≤ 1 * z2 + 0)
    (_d3 : 1 ≤ 1 * z3 + 0)
    (_d4 : 2 ≤ 1 * z4 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 21 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx1 := Nat.zero_le x1
  have nnx3 := Nat.zero_le x3
  have nnx5 := Nat.zero_le x5
  have nnx6 := Nat.zero_le x6
  have nnx7 := Nat.zero_le x7
  have nnx8 := Nat.zero_le x8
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
  linarith

end ZL.Acht.Mehr.G1.F384
