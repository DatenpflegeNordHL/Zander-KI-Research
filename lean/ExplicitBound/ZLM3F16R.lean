/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G3.F16
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 x3 x4 x5 x6 x7 x8 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 z0 z1 u v : ℕ}
    (_cx5 : x5 ≤ 2)
    (_f2 : 1 ≤ 1 * y2 + (x1 + (0)))
    (_f4 : 1 ≤ 1 * y4 + (x4 + (0)))
    (_f6 : 2 ≤ 1 * y6 + (x0 + (x0 + (x6 + (0)))))
    (_f7 : 4 ≤ 1 * y7 + (x7 + (0)))
    (_f8 : 2 ≤ 2 * y8 + (x0 + (x8 + (0))))
    (_f10 : 5 ≤ 5 * y10 + (x1 + (x2 + (x5 + (0)))))
    (_f11 : 4 ≤ 4 * y11 + (x1 + (x3 + (x6 + (0)))))
    (_f12 : 8 ≤ 4 * y12 + (x2 + (x3 + (x4 + (x4 + (x7 + (0)))))))
    (_f13 : 8 ≤ 4 * y13 + (x5 + (x6 + (x7 + (x8 + (x8 + (0)))))))
    (_a3_401 : x0 + (x4 + (x7 + (x8 + (y0 + (y2 + (y10 + (y11 + (z0 + (z1 + (0)))))))))) ≤ u)
    (_a3_479 : x0 + (x1 + (x2 + (x3 + (x4 + (x6 + (x7 + (x8 + (z1 + (0))))))))) ≤ u)
    (_a3_507 : x0 + (x1 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (z0 + (0))))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (y12 + (y13 + (z0 + (z1 + (0)))))))))))))))) ≤ v)
    (_a4_2 : x1 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y12 + (y13 + (z0 + (z1 + (0))))))))))) ≤ v)
    (_d0 : 2 ≤ 1 * z0 + 0)
    (_d1 : 2 ≤ 1 * z1 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 16 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx1 := Nat.zero_le x1
  have nnx2 := Nat.zero_le x2
  have nnx3 := Nat.zero_le x3
  have nnx4 := Nat.zero_le x4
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
  have nny12 := Nat.zero_le y12
  have nny13 := Nat.zero_le y13
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  linarith

end ZL.Acht.Mehr.G3.F16
