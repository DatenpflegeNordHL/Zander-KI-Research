/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G5.F0
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 u v : ℕ}
    (_cy4 : y4 ≤ 1)
    (_f0 : 4 ≤ 4 * y0 + (x0 + (x1 + (x2 + (x3 + (x6 + (0)))))))
    (_f0_0 : 3 ≤ 3 * y0 + (x1 + (x2 + (x3 + (x6 + (0))))))
    (_f0_2 : 3 ≤ 3 * y0 + (x0 + (x1 + (x3 + (x6 + (0))))))
    (_f1 : 2 ≤ 2 * y1 + (x0 + (x2 + (0))))
    (_f1_0 : 1 ≤ 1 * y1 + (x2 + (0)))
    (_f1_2 : 1 ≤ 1 * y1 + (x0 + (0)))
    (_f2 : 3 ≤ 1 * y2 + (x1 + (x3 + (0))))
    (_f3 : 4 ≤ 4 * y3 + (x0 + (x1 + (x4 + (x5 + (x6 + (0)))))))
    (_f3_0_6 : 2 ≤ 2 * y3 + (x1 + (x4 + (x5 + (0)))))
    (_f3_4 : 3 ≤ 3 * y3 + (x0 + (x1 + (x5 + (x6 + (0))))))
    (_f4 : 2 ≤ 2 * y4 + (x0 + (x4 + (0))))
    (_f4_0 : 1 ≤ 1 * y4 + (x4 + (0)))
    (_f4_4 : 1 ≤ 1 * y4 + (x0 + (0)))
    (_f5 : 3 ≤ 1 * y5 + (x1 + (x5 + (0))))
    (_f6_0 : 3 ≤ 3 * y6 + (x1 + (x6 + (0))))
    (_f6_0_6 : 2 ≤ 2 * y6 + (x1 + (0)))
    (_f6_1 : 1 ≤ 1 * y6 + (x0 + (x6 + (0))))
    (_f7 : 4 ≤ 4 * y7 + (x2 + (x3 + (x4 + (x5 + (x6 + (0)))))))
    (_f7_2 : 3 ≤ 3 * y7 + (x3 + (x4 + (x5 + (x6 + (0))))))
    (_f7_4 : 3 ≤ 3 * y7 + (x2 + (x3 + (x5 + (x6 + (0))))))
    (_f8 : 2 ≤ 2 * y8 + (x2 + (x4 + (0))))
    (_f8_2 : 1 ≤ 1 * y8 + (x4 + (0)))
    (_f8_4 : 1 ≤ 1 * y8 + (x2 + (0)))
    (_f9 : 3 ≤ 1 * y9 + (x3 + (x5 + (0))))
    (_f10 : 4 ≤ 4 * y10 + (x2 + (x3 + (x6 + (0)))))
    (_f10_2 : 3 ≤ 3 * y10 + (x3 + (x6 + (0))))
    (_f10_3 : 1 ≤ 1 * y10 + (x2 + (x6 + (0))))
    (_f11 : 4 ≤ 4 * y11 + (x4 + (x5 + (x6 + (0)))))
    (_f11_4 : 3 ≤ 3 * y11 + (x5 + (x6 + (0))))
    (_f11_6 : 3 ≤ 3 * y11 + (x4 + (x5 + (0))))
    (_a3_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (0)))))))))))) ≤ u)
    (_a3_12 : x2 + (x3 + (y3 + (y4 + (y5 + (y6 + (y11 + (0))))))) ≤ u)
    (_a3_106 : x1 + (x3 + (x5 + (x6 + (y1 + (y4 + (y8 + (0))))))) ≤ u)
    (_a3_127 : x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (0))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (0)))))))))))) ≤ v)
    (_a4_4 : x2 + (y2 + (y3 + (y4 + (y5 + (y6 + (y9 + (y11 + (0)))))))) ≤ v)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 12 ≤ u+v := by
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
  by_cases h2 : u ≤ 5
  · linarith
  · have gth2 := Nat.succ_le_of_lt (not_le.mp h2)
    by_cases h4 : x0 ≤ 0
    · linarith
    · have gth4 := Nat.succ_le_of_lt (not_le.mp h4)
      by_cases h6 : x2 ≤ 0
      · linarith
      · have gth6 := Nat.succ_le_of_lt (not_le.mp h6)
        by_cases h8 : y10 ≤ 0
        · linarith
        · have gth8 := Nat.succ_le_of_lt (not_le.mp h8)
          linarith

end ZL.Acht.Mehr.G5.F0
