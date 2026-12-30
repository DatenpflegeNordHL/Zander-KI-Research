/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G1.F16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 z0 z1 u v : ℕ}
    (_cx5 : x5 ≤ 1)
    (_cx6 : x6 ≤ 1)
    (_f1 : 2 ≤ 2 * y1 + (x0 + (0)))
    (_f3 : 2 ≤ 2 * y3 + (x1 + (0)))
    (_f4 : 1 ≤ 1 * y4 + (x2 + (0)))
    (_f5 : 2 ≤ 1 * y5 + (x3 + (0)))
    (_f6 : 2 ≤ 1 * y6 + (x4 + (0)))
    (_f7_6 : 8 ≤ 4 * y7 + (x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x5 + (0)))))))))
    (_f8 : 8 ≤ 4 * y8 + (x0 + (x2 + (x3 + (x5 + (x5 + (0)))))))
    (_f8_0 : 6 ≤ 3 * y8 + (x2 + (x3 + (x5 + (x5 + (0))))))
    (_f8_0_5 : 4 ≤ 2 * y8 + (x2 + (x3 + (0))))
    (_f9 : 8 ≤ 4 * y9 + (x1 + (x2 + (x4 + (x6 + (x6 + (0)))))))
    (_f9_6 : 6 ≤ 3 * y9 + (x1 + (x2 + (x4 + (0)))))
    (_f10 : 8 ≤ 2 * y10 + (x3 + (x4 + (0))))
    (_f10_3 : 4 ≤ 1 * y10 + (x4 + (0)))
    (_f10_4 : 4 ≤ 1 * y10 + (x3 + (0)))
    (_f11_5 : 1 ≤ 1 * y11 + (x6 + (0)))
    (_f11_6 : 1 ≤ 1 * y11 + (x5 + (0)))
    (_a3_28 : x2 + (x3 + (x4 + (y1 + (y3 + (y11 + (z0 + (z1 + (0)))))))) ≤ u)
    (_a3_31 : x0 + (x1 + (x2 + (x3 + (x4 + (y11 + (z0 + (0))))))) ≤ u)
    (_a3_124 : x2 + (x3 + (x4 + (x5 + (x6 + (y1 + (y3 + (z0 + (z1 + (0))))))))) ≤ u)
    (_a3_126 : x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (y1 + (z0 + (0)))))))) ≤ u)
    (_a3_127 : x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (z0 + (0)))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (z0 + (z1 + (0)))))))))))))) ≤ v)
    (_a4_2 : x1 + (y0 + (y1 + (y4 + (y5 + (y6 + (y8 + (y10 + (y11 + (z0 + (0)))))))))) ≤ v)
    (_a4_3 : x0 + (x1 + (y4 + (y5 + (y6 + (y10 + (y11 + (z0 + (0)))))))) ≤ v)
    (_d0 : 2 ≤ 1 * z0 + 0)
    (_d1 : 2 ≤ 1 * z1 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 21 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx1 := Nat.zero_le x1
  have nnx2 := Nat.zero_le x2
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
  by_cases h2 : y8 ≤ 0
  · by_cases h4 : y3 ≤ 0
    · linarith
    · have gth4 := Nat.succ_le_of_lt (not_le.mp h4)
      linarith
  · have gth2 := Nat.succ_le_of_lt (not_le.mp h2)
    by_cases h4 : y9 ≤ 0
    · linarith
    · have gth4 := Nat.succ_le_of_lt (not_le.mp h4)
      by_cases h6 : x5 ≤ 0
      · linarith
      · have gth6 := Nat.succ_le_of_lt (not_le.mp h6)
        linarith

end ZL.Acht.Mehr.G1.F16384
