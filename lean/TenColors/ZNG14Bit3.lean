/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14Bit

open Finset
namespace Kern.ZN.G14
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem c110000 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false false false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c110001 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false false false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c110010 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false false true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c110011 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false false true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c110100 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false true false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c110101 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false true false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c110110 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false true true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c110111 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false true true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c111000 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true false false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c111001 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true false false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c111010 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true false true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c111011 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true false true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c111100 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true true false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c111101 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true true false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c111110 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true true true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c111111 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true true true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c11000 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false false false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c110000
  · exact c110001
theorem c11001 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false false true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c110010
  · exact c110011
theorem c11010 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false true false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c110100
  · exact c110101
theorem c11011 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false true true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c110110
  · exact c110111
theorem c11100 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true false false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c111000
  · exact c111001
theorem c11101 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true false true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c111010
  · exact c111011
theorem c11110 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true true false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c111100
  · exact c111101
theorem c11111 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true true true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c111110
  · exact c111111
theorem c1100 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false false x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c11000
  · exact c11001
theorem c1101 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false true x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c11010
  · exact c11011
theorem c1110 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true false x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c11100
  · exact c11101
theorem c1111 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true true x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c11110
  · exact c11111
theorem c110 : ∀ x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true false x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c1100
  · exact c1101
theorem c111 : ∀ x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true true x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c1110
  · exact c1111
theorem c11 : ∀ x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond true true x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c110
  · exact c111
end Kern.ZN.G14
