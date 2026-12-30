/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Max

namespace Kern.ZN.Z12
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem good4_4 : good 4 4 = true := by decide +kernel
theorem good5_4 : good 5 4 = true := by decide +kernel
theorem good6_4 : good 6 4 = true := by decide +kernel
end Kern.ZN.Z12
