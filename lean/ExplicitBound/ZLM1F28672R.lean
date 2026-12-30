/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G1.F28672
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 y0 y1 y2 z0 z1 z2 z3 z4 u v : ℕ}
    (_f2 : 12 ≤ 2 * y2 + (x0 + (x0 + (0))))
    (_a3_1 : x0 + (z0 + (z1 + (z2 + (z3 + (z4 + (0)))))) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (z0 + (z1 + (z2 + (z3 + (z4 + (0)))))))) ≤ v)
    (_d0 : 3 ≤ 1 * z0 + 0)
    (_d1 : 1 ≤ 1 * z1 + 0)
    (_d2 : 2 ≤ 1 * z2 + 0)
    (_d3 : 2 ≤ 1 * z3 + 0)
    (_d4 : 1 ≤ 1 * z4 + 0)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 21 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nny0 := Nat.zero_le y0
  have nny1 := Nat.zero_le y1
  have nny2 := Nat.zero_le y2
  have nnz0 := Nat.zero_le z0
  have nnz1 := Nat.zero_le z1
  have nnz2 := Nat.zero_le z2
  have nnz3 := Nat.zero_le z3
  have nnz4 := Nat.zero_le z4
  linarith

end ZL.Acht.Mehr.G1.F28672
