/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14Bit

open Finset
namespace Kern.ZN.G14
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem c100000 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false false false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c100001 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false false false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c100010 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false false true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c100011 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false false true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c100100 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false true false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c100101 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false true false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c100110 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false true true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c100111 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false true true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c101000 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true false false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c101001 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true false false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c101010 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true false true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c101011 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true false true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c101100 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true true false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c101101 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true true false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c101110 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true true true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c101111 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true true true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c10000 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false false false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c100000
  · exact c100001
theorem c10001 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false false true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c100010
  · exact c100011
theorem c10010 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false true false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c100100
  · exact c100101
theorem c10011 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false true true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c100110
  · exact c100111
theorem c10100 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true false false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c101000
  · exact c101001
theorem c10101 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true false true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c101010
  · exact c101011
theorem c10110 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true true false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c101100
  · exact c101101
theorem c10111 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true true true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c101110
  · exact c101111
theorem c1000 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false false x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c10000
  · exact c10001
theorem c1001 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false true x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c10010
  · exact c10011
theorem c1010 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true false x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c10100
  · exact c10101
theorem c1011 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true true x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c10110
  · exact c10111
theorem c100 : ∀ x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false false x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c1000
  · exact c1001
theorem c101 : ∀ x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false true x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c1010
  · exact c1011
theorem c10 : ∀ x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true false x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c100
  · exact c101
end Kern.ZN.G14
