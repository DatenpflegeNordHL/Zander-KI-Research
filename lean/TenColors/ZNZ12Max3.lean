/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Max

namespace Kern.ZN.Z12
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem good3_3 : good 3 3 = true := by decide +kernel
theorem good4_3 : good 4 3 = true := by decide +kernel
theorem good5_3 : good 5 3 = true := by decide +kernel
end Kern.ZN.Z12
