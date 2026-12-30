/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G4.F0
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 y6 y7 u v : ℕ}
    (_f0 : 2 ≤ 1 * y0 + (x1 + (0)))
    (_f2 : 3 ≤ 1 * y2 + (x3 + (0)))
    (_f3 : 3 ≤ 1 * y3 + (x0 + (x0 + (x0 + (x5 + (0))))))
    (_f4_1_3 : 5 ≤ 5 * y4 + (x2 + (x4 + (x5 + (0)))))
    (_f5_1 : 3 ≤ 3 * y5 + (x3 + (0)))
    (_f5_3 : 2 ≤ 2 * y5 + (x1 + (0)))
    (_f6_1 : 6 ≤ 3 * y6 + (x2 + (x2 + (x4 + (0)))))
    (_f7_3 : 9 ≤ 3 * y7 + (x4 + (x5 + (x5 + (0)))))
    (_f7_3_5 : 3 ≤ 1 * y7 + (x4 + (0)))
    (_a3_63 : x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (0)))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (0)))))))) ≤ v)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 12 ≤ u+v := by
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
  linarith

end ZL.Acht.Mehr.G4.F0
