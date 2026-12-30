/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14Bit0
import TenColors.ZNG14Bit1
import TenColors.ZNG14Bit2
import TenColors.ZNG14Bit3

open Finset
namespace Kern.ZN.G14
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem c0 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c00
  · exact c01
theorem c1 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c10
  · exact c11
theorem c : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c0
  · exact c1
end Kern.ZN.G14
