/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G2.F0
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 u v : ℕ}
    (_f1 : 4 ≤ 2 * y1 + (x0 + (x3 + (0))))
    (_f1_0 : 2 ≤ 1 * y1 + (x3 + (0)))
    (_f1_3 : 2 ≤ 1 * y1 + (x0 + (0)))
    (_f2 : 4 ≤ 1 * y2 + (x1 + (x4 + (0))))
    (_f3 : 1 ≤ 1 * y3 + (x2 + (x5 + (0))))
    (_f4 : 4 ≤ 4 * y4 + (x0 + (x1 + (x2 + (x6 + (0))))))
    (_f5 : 2 ≤ 2 * y5 + (x0 + (0)))
    (_f6 : 2 ≤ 1 * y6 + (x1 + (0)))
    (_f7 : 8 ≤ 4 * y7 + (x0 + (x1 + (x2 + (x2 + (x6 + (0)))))))
    (_f7_0 : 6 ≤ 3 * y7 + (x1 + (x2 + (x2 + (x6 + (0))))))
    (_f7_0_2 : 4 ≤ 2 * y7 + (x1 + (x6 + (0))))
    (_f8 : 4 ≤ 4 * y8 + (x3 + (x4 + (x5 + (x6 + (0))))))
    (_f9 : 2 ≤ 2 * y9 + (x3 + (0)))
    (_f10 : 2 ≤ 1 * y10 + (x4 + (0)))
    (_f11 : 8 ≤ 4 * y11 + (x3 + (x4 + (x5 + (x5 + (x6 + (0)))))))
    (_f11_3 : 6 ≤ 3 * y11 + (x4 + (x5 + (x5 + (x6 + (0))))))
    (_f11_3_6 : 4 ≤ 2 * y11 + (x4 + (x5 + (x5 + (0)))))
    (_f12 : 1 ≤ 1 * y12 + (x6 + (0)))
    (_a3_63 : x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (y12 + (0))))))) ≤ u)
    (_a3_82 : x1 + (x4 + (x6 + (y1 + (y3 + (y5 + (y9 + (0))))))) ≤ u)
    (_a3_83 : x0 + (x1 + (x4 + (x6 + (y3 + (y9 + (0)))))) ≤ u)
    (_a3_91 : x0 + (x1 + (x3 + (x4 + (x6 + (y3 + (0)))))) ≤ u)
    (_a3_118 : x1 + (x2 + (x4 + (x5 + (x6 + (y1 + (y5 + (y9 + (0)))))))) ≤ u)
    (_a3_119 : x0 + (x1 + (x2 + (x4 + (x5 + (x6 + (y9 + (0))))))) ≤ u)
    (_a3_126 : x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (y5 + (0))))))) ≤ u)
    (_a3_127 : x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (0))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (y11 + (y12 + (0))))))))))))) ≤ v)
    (_a4_1 : x0 + (y2 + (y3 + (y6 + (y8 + (y9 + (y10 + (y11 + (y12 + (0))))))))) ≤ v)
    (_a4_8 : x3 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y10 + (y12 + (0))))))))) ≤ v)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 14 ≤ u+v := by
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
  have nny12 := Nat.zero_le y12
  by_cases h2 : x6 ≤ 0
  · linarith
  · have gth2 := Nat.succ_le_of_lt (not_le.mp h2)
    by_cases h4 : y5 ≤ 0
    · by_cases h6 : y3 ≤ 0
      · linarith
      · have gth6 := Nat.succ_le_of_lt (not_le.mp h6)
        linarith
    · have gth4 := Nat.succ_le_of_lt (not_le.mp h4)
      by_cases h6 : y9 ≤ 0
      · linarith
      · have gth6 := Nat.succ_le_of_lt (not_le.mp h6)
        linarith

end ZL.Acht.Mehr.G2.F0
