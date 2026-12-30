/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM22Z

namespace Kern.ZN.M22
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem tab0 : correct 0 ∧ ∀ t : S, enough 0 t := by decide +kernel
theorem tab1 : correct 1 ∧ ∀ t : S, enough 1 t := by decide +kernel
theorem tab2 : correct 2 ∧ ∀ t : S, enough 2 t := by decide +kernel
end Kern.ZN.M22
