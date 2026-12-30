/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM22Z

namespace Kern.ZN.M22
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem tab9 : correct 9 ∧ ∀ t : S, enough 9 t := by decide +kernel
theorem tab10 : correct 10 ∧ ∀ t : S, enough 10 t := by decide +kernel
theorem tab11 : correct 11 ∧ ∀ t : S, enough 11 t := by decide +kernel
end Kern.ZN.M22
