/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G0.F6400
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x2 x3 y0 y1 y2 y3 y4 y5 y6 y7 z0 z1 z2 z3 z4 z5 z6 u v : ℕ}
    (_f4 : 4 ≤ 2 * y4 + (x2 + (0)))
    (_f5 : 8 ≤ 2 * y5 + (x2 + (x3 + (x3 + (0)))))
    (_a3_12 : x2 + (x3 + (y7 + (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + (z6 + (0)))))))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (y4 + (y5 + (y6 + (y7 + (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + (z6 + (0))))))))))))))) ≤ v)
    (_d0 : 1 ≤ 1 * z0 + 0)
    (_d1 : 2 ≤ 1 * z1 + 0)
    (_d2 : 1 ≤ 1 * z2 + 0)
    (_d3 : 2 ≤ 1 * z3 + 0)
    (_d4 : 1 ≤ 1 * z4 + 0)
    (_d5 : 2 ≤ 1 * z5 + 0)
    (_d6 : 2 ≤ 1 * z6 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 26 ≤ u+v := by
  have nnx2 := Nat.zero_le x2
  have nnx3 := Nat.zero_le x3
  have nny0 := Nat.zero_le y0
  have nny1 := Nat.zero_le y1
  have nny2 := Nat.zero_le y2
  have nny3 := Nat.zero_le y3
  have nny4 := Nat.zero_le y4
  have nny5 := Nat.zero_le y5
  have nny6 := Nat.zero_le y6
  have nny7 := Nat.zero_le y7
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  have nnz2 := Nat.zero_le z2
  have nnz3 := Nat.zero_le z3
  have nnz4 := Nat.zero_le z4
  have nnz5 := Nat.zero_le z5
  have nnz6 := Nat.zero_le z6
  linarith

end ZL.Acht.Mehr.G0.F6400
