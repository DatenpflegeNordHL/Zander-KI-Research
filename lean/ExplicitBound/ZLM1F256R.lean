/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G1.F256
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x2 x3 x4 x5 x6 x7 x8 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 z0 z1 u v : ℕ}
    (_f2_0 : 1 ≤ 1 * y2 + (x4 + (0)))
    (_f2_4 : 1 ≤ 1 * y2 + (x0 + (0)))
    (_f4 : 3 ≤ 1 * y4 + (x2 + (x5 + (0))))
    (_f5 : 3 ≤ 1 * y5 + (x3 + (0)))
    (_f7_0_1 : 1 ≤ 1 * y7 + (x6 + (0)))
    (_f7_1_6 : 1 ≤ 1 * y7 + (x0 + (0)))
    (_f8 : 4 ≤ 4 * y8 + (x0 + (x2 + (x7 + (0)))))
    (_f8_0 : 3 ≤ 3 * y8 + (x2 + (x7 + (0))))
    (_f8_0_7 : 2 ≤ 2 * y8 + (x2 + (0)))
    (_f8_7 : 3 ≤ 3 * y8 + (x0 + (x2 + (0))))
    (_f9_1 : 9 ≤ 3 * y9 + (x2 + (x3 + (x3 + (x8 + (0))))))
    (_f11 : 4 ≤ 4 * y11 + (x4 + (x5 + (x7 + (0)))))
    (_f11_4 : 3 ≤ 3 * y11 + (x5 + (x7 + (0))))
    (_f11_5 : 1 ≤ 1 * y11 + (x4 + (x7 + (0))))
    (_f12_5 : 3 ≤ 1 * y12 + (x8 + (0)))
    (_f12_8 : 3 ≤ 1 * y12 + (x5 + (0)))
    (_f13 : 4 ≤ 4 * y13 + (x6 + (x7 + (x8 + (0)))))
    (_f13_6 : 3 ≤ 3 * y13 + (x7 + (x8 + (0))))
    (_f13_8 : 1 ≤ 1 * y13 + (x6 + (x7 + (0))))
    (_a3_296 : x3 + (x5 + (x8 + (y0 + (y2 + (y7 + (y8 + (z0 + (z1 + (0))))))))) ≤ u)
    (_a3_428 : x2 + (x3 + (x5 + (x7 + (x8 + (y0 + (y2 + (y7 + (z0 + (z1 + (0)))))))))) ≤ u)
    (_a3_509 : x0 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (z0 + (0))))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (y12 + (y13 + (z0 + (z1 + (0)))))))))))))))) ≤ v)
    (_a4_81 : x0 + (x4 + (x6 + (y3 + (y4 + (y5 + (y9 + (y12 + (z0 + (0))))))))) ≤ v)
    (_d0 : 3 ≤ 1 * z0 + 0)
    (_d1 : 1 ≤ 1 * z1 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 21 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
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
  by_cases h2 : x0 ≤ 0
  · linarith
  · have gth2 := Nat.succ_le_of_lt (not_le.mp h2)
    linarith

end ZL.Acht.Mehr.G1.F256
