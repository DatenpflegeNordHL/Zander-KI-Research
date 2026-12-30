/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G0.F16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 z0 u v : ℕ}
    (_cx4 : x4 ≤ 6)
    (_f1 : 10 ≤ 10 * y1 + (x0 + (x1 + (x3 + (x4 + (0))))))
    (_f1_4 : 4 ≤ 4 * y1 + (x0 + (x1 + (x3 + (0)))))
    (_f2_0 : 4 ≤ 4 * y2 + (x1 + (0)))
    (_f2_1 : 1 ≤ 1 * y2 + (x0 + (0)))
    (_f3 : 10 ≤ 10 * y3 + (x0 + (x2 + (x3 + (x5 + (0))))))
    (_f4_0 : 4 ≤ 4 * y4 + (x2 + (0)))
    (_f4_2 : 1 ≤ 1 * y4 + (x0 + (0)))
    (_f5 : 4 ≤ 4 * y5 + (x0 + (x3 + (0))))
    (_f5_0 : 3 ≤ 3 * y5 + (x3 + (0)))
    (_f7 : 16 ≤ 4 * y7 + (x1 + (x3 + (x4 + (x4 + (0))))))
    (_f7_1 : 12 ≤ 3 * y7 + (x3 + (x4 + (x4 + (0)))))
    (_f7_4 : 4 ≤ 1 * y7 + (x1 + (x3 + (0))))
    (_f8 : 16 ≤ 4 * y8 + (x2 + (x3 + (x5 + (x5 + (0))))))
    (_f8_2 : 12 ≤ 3 * y8 + (x3 + (x5 + (x5 + (0)))))
    (_f8_5 : 4 ≤ 1 * y8 + (x2 + (x3 + (0))))
    (_f9 : 12 ≤ 2 * y9 + (x4 + (x5 + (0))))
    (_f9_4 : 6 ≤ 1 * y9 + (x5 + (0)))
    (_f9_5 : 6 ≤ 1 * y9 + (x4 + (0)))
    (_a3_56 : x3 + (x4 + (x5 + (y0 + (y2 + (y4 + (z0 + (0))))))) ≤ u)
    (_a3_63 : x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (0)))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (z0 + (0))))))))))) ≤ v)
    (_a4_1 : x0 + (y6 + (y7 + (y8 + (y9 + (z0 + (0)))))) ≤ v)
    (_d0 : 4 ≤ 1 * z0 + 0)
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
  have nny9 := Nat.zero_le y9
  have nnz0 := Nat.zero_le z0
  by_cases h2 : x0 ≤ 0
  · linarith
  · have gth2 := Nat.succ_le_of_lt (not_le.mp h2)
    by_cases h4 : y2 ≤ 0
    · by_cases h6 : y3 ≤ 0
      · linarith
      · have gth6 := Nat.succ_le_of_lt (not_le.mp h6)
        linarith
    · have gth4 := Nat.succ_le_of_lt (not_le.mp h4)
      by_cases h6 : y1 ≤ 0
      · by_cases h8 : y7 ≤ 0
        · linarith
        · have gth8 := Nat.succ_le_of_lt (not_le.mp h8)
          linarith
      · have gth6 := Nat.succ_le_of_lt (not_le.mp h6)
        linarith

end ZL.Acht.Mehr.G0.F16384
