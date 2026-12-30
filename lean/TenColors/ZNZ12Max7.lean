/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Max

namespace Kern.ZN.Z12
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem good7_7 : good 7 7 = true := by decide +kernel
theorem good8_7 : good 8 7 = true := by decide +kernel
theorem good9_7 : good 9 7 = true := by decide +kernel
end Kern.ZN.Z12
