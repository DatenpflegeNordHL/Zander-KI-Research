/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Tab20
import TenColors.ZNZ12Tab21
import TenColors.ZNZ12Tab22

namespace Kern.ZN.Z12
theorem case2 : testZ mult s E [3, 4, 5, 6, 7, 9] (fun i => if i = 2 then 2 else 0) = true := by
  apply nextLetter
  · exact case20
  · exact case21
  · exact case22
end Kern.ZN.Z12
