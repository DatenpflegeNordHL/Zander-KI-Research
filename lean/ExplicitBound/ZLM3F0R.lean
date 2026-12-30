/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G3.F0
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 u v : ℕ}
    (_f2 : 3 ≤ 1 * y2 + (x2 + (0)))
    (_f4 : 4 ≤ 2 * y4 + (x0 + (x0 + (x4 + (0)))))
    (_f4_0 : 2 ≤ 1 * y4 + (x4 + (0)))
    (_f4_4 : 2 ≤ 1 * y4 + (x0 + (x0 + (0))))
    (_f5 : 6 ≤ 1 * y5 + (x1 + (x1 + (x5 + (0)))))
    (_f6 : 4 ≤ 4 * y6 + (x0 + (x1 + (x6 + (0)))))
    (_f7 : 10 ≤ 10 * y7 + (x2 + (x3 + (x4 + (x5 + (x6 + (0)))))))
    (_f7_2_4 : 5 ≤ 5 * y7 + (x3 + (x5 + (x6 + (0)))))
    (_f7_2_4_6 : 4 ≤ 4 * y7 + (x3 + (x5 + (0))))
    (_f7_2_6 : 6 ≤ 6 * y7 + (x3 + (x4 + (x5 + (0)))))
    (_f8_2 : 2 ≤ 2 * y8 + (x4 + (0)))
    (_f8_4 : 3 ≤ 3 * y8 + (x2 + (0)))
    (_f9_2 : 9 ≤ 3 * y9 + (x3 + (x3 + (x5 + (0)))))
    (_f9_2_5 : 3 ≤ 1 * y9 + (x3 + (x3 + (0))))
    (_f10 : 8 ≤ 4 * y10 + (x4 + (x5 + (x6 + (x6 + (0))))))
    (_f10_4 : 6 ≤ 3 * y10 + (x5 + (x6 + (x6 + (0)))))
    (_f10_4_6 : 4 ≤ 2 * y10 + (x5 + (0)))
    (_f10_5 : 2 ≤ 1 * y10 + (x4 + (x6 + (x6 + (0)))))
    (_a3_127 : x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (0))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (0))))))))))) ≤ v)
    (_a4_1 : x0 + (y1 + (y2 + (y5 + (y7 + (y8 + (y9 + (y10 + (0)))))))) ≤ v)
    (_a4_4 : x2 + (y3 + (y4 + (y5 + (y6 + (y10 + (0)))))) ≤ v)
    (_a4_20 : x2 + (x4 + (y5 + (y6 + (0)))) ≤ v)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 16 ≤ u+v := by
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
  by_cases h2 : y6 ≤ 0
  · linarith
  · have gth2 := Nat.succ_le_of_lt (not_le.mp h2)
    by_cases h4 : y8 ≤ 0
    · linarith
    · have gth4 := Nat.succ_le_of_lt (not_le.mp h4)
      linarith

end ZL.Acht.Mehr.G3.F0
