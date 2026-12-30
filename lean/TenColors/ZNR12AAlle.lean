/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR12A0
import TenColors.ZNR12A1
import TenColors.ZNR12A2
import TenColors.ZNR12A3

namespace Kern.ZN.Wort.r12a
theorem ok : test s E s.R (fun _ => 0) = true := by
  apply nextLetter
  · exact case0
  · exact case1
  · exact case2
  · exact case3
end Kern.ZN.Wort.r12a
