/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith

namespace ZL.Acht.Mehr.G0.F0
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem zahlen {x0 x1 y0 y1 y2 y3 u v : ℕ}
    (_f0 : 10 ≤ 10 * y0 + (x0 + (0)))
    (_f1 : 60 ≤ 10 * y1 + (x0 + (x0 + (x1 + (x1 + (x1 + (0)))))))
    (_f2 : 30 ≤ 5 * y2 + (x0 + (x0 + (0))))
    (_f3 : 60 ≤ 4 * y3 + (x0 + (x1 + (x1 + (x1 + (0))))))
    (_a3_2 : x1 + (y0 + (y2 + (0))) ≤ u)
    (_a3_3 : x0 + (x1 + (0)) ≤ u)
    (_a4_0 : y0 + (y1 + (y2 + (y3 + (0)))) ≤ v)
    (_u : 5 ≤ u) (_v : 5 ≤ v) : 26 ≤ u+v := by
  have nnx0 := Nat.zero_le x0
  have nnx1 := Nat.zero_le x1
  have nny0 := Nat.zero_le y0
  have nny1 := Nat.zero_le y1
  have nny2 := Nat.zero_le y2
  have nny3 := Nat.zero_le y3
  linarith

end ZL.Acht.Mehr.G0.F0
