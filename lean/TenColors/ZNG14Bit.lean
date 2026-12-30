/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNBlock

open Finset
namespace Kern.ZN.G14
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def fee (i : ℕ) := ([1739, 6015, 5150, 5804, 8368, 8592, 1783] : List ℕ).getD i 0
def bit (b : Bool) : ℕ := if b then 1 else 0
def bad (i : ℕ) : ℕ := if 5 ≤ i then 1 else 0
def left (a : ℕ) := fee a * (60 + 8*a)
def right (e a b : ℕ) := fee a * (10*e + 80*b)
def expr4 (x0 x1 x2 x3 x4 x5 : Bool) := bit x0 + (bit x1 + (bit x2 + (bit x3 + (bit x4 + (bit x5 + 0)))))
def expr5 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool) := bit x0 + (bit x1 + (bit x2 + (bit x3 + (bit x4 + (bit x5 + (bit x6 + (bit x7 + (bit x8 + (bit x9 + 0)))))))))
def expr6 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) := bit x0 + (bit x1 + (bit x2 + (bit x3 + (bit x4 + (bit x5 + (bit x6 + (bit x7 + (bit x8 + (bit x9 + (bit x10 + (bit x11 + (bit x12 + (bit x13 + (bit x14 + 0))))))))))))))
def cond (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) :=
  decide (1000000 * (bad (expr5 x0 x1 x2 x3 x5 x6 x7 x9 x10 x12) + (bad (expr5 x0 x1 x2 x4 x5 x6 x8 x9 x11 x13) + (bad (expr5 x0 x1 x3 x4 x5 x7 x8 x10 x11 x14) + (bad (expr5 x0 x2 x3 x4 x6 x7 x8 x12 x13 x14) + (bad (expr5 x1 x2 x3 x4 x9 x10 x11 x12 x13 x14) + (bad (expr5 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) + 0)))))) +
    (left (expr4 x0 x1 x2 x5 x6 x9) + (left (expr4 x0 x1 x3 x5 x7 x10) + (left (expr4 x0 x1 x4 x5 x8 x11) + (left (expr4 x0 x2 x3 x6 x7 x12) + (left (expr4 x0 x2 x4 x6 x8 x13) + (left (expr4 x0 x3 x4 x7 x8 x14) + (left (expr4 x1 x2 x3 x9 x10 x12) + (left (expr4 x1 x2 x4 x9 x11 x13) + (left (expr4 x1 x3 x4 x10 x11 x14) + (left (expr4 x2 x3 x4 x12 x13 x14) + (left (expr4 x5 x6 x7 x9 x10 x12) + (left (expr4 x5 x6 x8 x9 x11 x13) + (left (expr4 x5 x7 x8 x10 x11 x14) + (left (expr4 x6 x7 x8 x12 x13 x14) + (left (expr4 x9 x10 x11 x12 x13 x14) + 0))))))))))))))) ≤
    2737110 + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x0 x1 x2 x5 x6 x9) (bit x14) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x0 x1 x3 x5 x7 x10) (bit x13) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x0 x1 x4 x5 x8 x11) (bit x12) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x0 x2 x3 x6 x7 x12) (bit x11) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x0 x2 x4 x6 x8 x13) (bit x10) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x0 x3 x4 x7 x8 x14) (bit x9) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x1 x2 x3 x9 x10 x12) (bit x8) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x1 x2 x4 x9 x11 x13) (bit x7) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x1 x3 x4 x10 x11 x14) (bit x6) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x2 x3 x4 x12 x13 x14) (bit x5) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x5 x6 x7 x9 x10 x12) (bit x4) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x5 x6 x8 x9 x11 x13) (bit x3) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x5 x7 x8 x10 x11 x14) (bit x2) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x6 x7 x8 x12 x13 x14) (bit x1) + (right (expr6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (expr4 x9 x10 x11 x12 x13 x14) (bit x0) + 0))))))))))))))))
end Kern.ZN.G14
