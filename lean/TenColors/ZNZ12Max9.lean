/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Max

namespace Kern.ZN.Z12
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem good9_9 : good 9 9 = true := by decide +kernel
theorem good10_9 : good 10 9 = true := by decide +kernel
theorem good11_9 : good 11 9 = true := by decide +kernel
end Kern.ZN.Z12
