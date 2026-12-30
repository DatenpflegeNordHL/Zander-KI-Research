/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Max

namespace Kern.ZN.Z12
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem good5_5 : good 5 5 = true := by decide +kernel
theorem good6_5 : good 6 5 = true := by decide +kernel
theorem good7_5 : good 7 5 = true := by decide +kernel
end Kern.ZN.Z12
