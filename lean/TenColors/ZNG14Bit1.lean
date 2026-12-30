/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14Bit

open Finset
namespace Kern.ZN.G14
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem c010000 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false false false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c010001 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false false false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c010010 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false false true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c010011 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false false true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c010100 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false true false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c010101 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false true false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c010110 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false true true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c010111 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false true true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c011000 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true false false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c011001 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true false false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c011010 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true false true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c011011 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true false true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c011100 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true true false false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c011101 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true true false true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c011110 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true true true false x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c011111 : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true true true true x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel
theorem c01000 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false false false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c010000
  · exact c010001
theorem c01001 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false false true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c010010
  · exact c010011
theorem c01010 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false true false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c010100
  · exact c010101
theorem c01011 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false true true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c010110
  · exact c010111
theorem c01100 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true false false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c011000
  · exact c011001
theorem c01101 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true false true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c011010
  · exact c011011
theorem c01110 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true true false x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c011100
  · exact c011101
theorem c01111 : ∀ x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true true true x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c011110
  · exact c011111
theorem c0100 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false false x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c01000
  · exact c01001
theorem c0101 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false true x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c01010
  · exact c01011
theorem c0110 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true false x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c01100
  · exact c01101
theorem c0111 : ∀ x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true true x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c01110
  · exact c01111
theorem c010 : ∀ x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true false x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c0100
  · exact c0101
theorem c011 : ∀ x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true true x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c0110
  · exact c0111
theorem c01 : ∀ x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool, cond false true x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  intro a; cases a
  · exact c010
  · exact c011
end Kern.ZN.G14
