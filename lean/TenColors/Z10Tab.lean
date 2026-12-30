/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10GradSum

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
theorem t9 : ∀ i j t : Fin 10, t.val ≤ j.val → j.val ≤ i.val →
    i.val+j.val+t.val ≤ 10 → 10 ≤ i.val+j.val+t.val*6 →
    12 ≤ mindest 9 i.val j.val t.val ∨ (i.val = 9 ∧ j.val = 1 ∧ t.val = 0) := by
  decide +kernel

theorem t7 : ∀ i j t : Fin 8, t.val ≤ j.val → j.val ≤ i.val →
    i.val+j.val+t.val ≤ 14 → 14 ≤ i.val+j.val+t.val*4 →
    22 ≤ mindest 7 i.val j.val t.val := by
  decide +kernel

end Kern.ZN.Z10
