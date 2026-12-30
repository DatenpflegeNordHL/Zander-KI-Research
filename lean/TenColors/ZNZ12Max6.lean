/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Max

namespace Kern.ZN.Z12
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem good6_6 : good 6 6 = true := by decide +kernel
theorem good7_6 : good 7 6 = true := by decide +kernel
theorem good8_6 : good 8 6 = true := by decide +kernel
end Kern.ZN.Z12
