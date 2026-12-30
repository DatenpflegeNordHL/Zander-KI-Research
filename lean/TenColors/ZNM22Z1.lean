/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM22Z

namespace Kern.ZN.M22
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem tab3 : correct 3 ∧ ∀ t : S, enough 3 t := by decide +kernel
theorem tab4 : correct 4 ∧ ∀ t : S, enough 4 t := by decide +kernel
theorem tab5 : correct 5 ∧ ∀ t : S, enough 5 t := by decide +kernel
end Kern.ZN.M22
