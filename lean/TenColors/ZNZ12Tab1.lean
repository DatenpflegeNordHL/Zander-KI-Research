/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Tab10
import TenColors.ZNZ12Tab11
import TenColors.ZNZ12Tab12

namespace Kern.ZN.Z12
theorem case1 : testZ mult s E [3, 4, 5, 6, 7, 9] (fun i => if i = 2 then 1 else 0) = true := by
  apply nextLetter
  · exact case10
  · exact case11
  · exact case12
end Kern.ZN.Z12
