/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14Bit

open Finset
namespace Kern.ZN.G14
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem c000000 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false false false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c000001 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false false false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c000010 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false false true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c000011 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false false true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c000100 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false true false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c000101 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false true false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c000110 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false true true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c000111 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false true true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c001000 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true false false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c001001 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true false false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c001010 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true false true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c001011 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true false true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c001100 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true true false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c001101 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true true false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c001110 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true true true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c001111 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true true true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c00000 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false false false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c000000
  · exact c000001
theorem c00001 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false false true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c000010
  · exact c000011
theorem c00010 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false true false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c000100
  · exact c000101
theorem c00011 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false true true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c000110
  · exact c000111
theorem c00100 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true false false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c001000
  · exact c001001
theorem c00101 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true false true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c001010
  · exact c001011
theorem c00110 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true true false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c001100
  · exact c001101
theorem c00111 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true true true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c001110
  · exact c001111
theorem c0000 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false false x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c00000
  · exact c00001
theorem c0001 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false true x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c00010
  · exact c00011
theorem c0010 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true false x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c00100
  · exact c00101
theorem c0011 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true true x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c00110
  · exact c00111
theorem c000 : ∀ x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false false x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c0000
  · exact c0001
theorem c001 : ∀ x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false true x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c0010
  · exact c0011
theorem c00 : ∀ x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false false x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c000
  · exact c001
end Kern.ZN.G14
