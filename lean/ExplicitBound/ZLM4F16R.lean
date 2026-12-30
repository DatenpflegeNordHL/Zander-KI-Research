/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G4.F16
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 z0 z1 u v : ℕ}
    (_cx1 : x1 ≤ 1)
    (_f1 : 1 ≤ 1 * y1 + (x0 + (0)))
    (_f4 : 3 ≤ 1 * y4 + (x5 + (0)))
    (_f5 : 3 ≤ 1 * y5 + (x6 + (0)))
    (_f7 : 5 ≤ 5 * y7 + (x0 + (x1 + (x3 + (0)))))
    (_f8 : 4 ≤ 4 * y8 + (x0 + (x2 + (x4 + (0)))))
    (_f9 : 4 ≤ 4 * y9 + (x1 + (x2 + (x5 + (0)))))
    (_f10 : 12 ≤ 4 * y10 + (x3 + (x4 + (x5 + (x6 + (x6 + (0)))))))
    (_a3_96 : x5 + (x6 + (y0 + (y1 + (y7 + (y8 + (z0 + (z1 + (0)))))))) ≤ u)
    (_a3_117 : x0 + (x2 + (x4 + (x5 + (x6 + (z0 + (z1 + (0))))))) ≤ u)
    (_a3_125 : x0 + (x2 + (x3 + (x4 + (x5 + (x6 + (z0 + (0))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (y8 + (y9 + (y10 + (z0 + (z1 + (0))))))))))))) ≤ v)
    (_d0 : 1 ≤ 1 * z0 + 0)
    (_d1 : 3 ≤ 1 * z1 + 0)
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
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  linarith

end ZL.Acht.Mehr.G4.F16
