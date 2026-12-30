/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Max

namespace Kern.ZN.Z12
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem good2_2 : good 2 2 = true := by decide +kernel
theorem good3_2 : good 3 2 = true := by decide +kernel
theorem good4_2 : good 4 2 = true := by decide +kernel
end Kern.ZN.Z12
