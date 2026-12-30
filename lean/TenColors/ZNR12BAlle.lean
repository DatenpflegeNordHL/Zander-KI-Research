/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR12B0
import TenColors.ZNR12B1
import TenColors.ZNR12B2

namespace Kern.ZN.Wort.r12b
theorem ok : test s E s.R (fun _ => 0) = true := by
  apply nextLetter
  · exact case0
  · exact case1
  · exact case2
end Kern.ZN.Wort.r12b
