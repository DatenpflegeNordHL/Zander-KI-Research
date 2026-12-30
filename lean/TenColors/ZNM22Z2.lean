/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM22Z

namespace Kern.ZN.M22
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem tab6 : correct 6 ∧ ∀ t : S, enough 6 t := by decide +kernel
theorem tab7 : correct 7 ∧ ∀ t : S, enough 7 t := by decide +kernel
theorem tab8 : correct 8 ∧ ∀ t : S, enough 8 t := by decide +kernel
end Kern.ZN.M22
