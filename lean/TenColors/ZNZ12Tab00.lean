/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Tab

namespace Kern.ZN.Z12
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem case00 : testZ mult s E [4, 5, 6, 7, 9] (fun i => if i = 3 then 0 else if i = 2 then 0 else 0) = true := by
  decide +kernel
end Kern.ZN.Z12
