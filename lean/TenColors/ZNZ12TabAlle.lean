/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Tab0
import TenColors.ZNZ12Tab1
import TenColors.ZNZ12Tab2

namespace Kern.ZN.Z12
theorem ok : testZ mult s E s.R (fun _ => 0) = true := by
  apply nextLetter
  · exact case0
  · exact case1
  · exact case2
end Kern.ZN.Z12
