/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Tab00
import TenColors.ZNZ12Tab01
import TenColors.ZNZ12Tab02

namespace Kern.ZN.Z12
theorem case0 : testZ mult s E [3, 4, 5, 6, 7, 9] (fun i => if i = 2 then 0 else 0) = true := by
  apply nextLetter
  · exact case00
  · exact case01
  · exact case02
end Kern.ZN.Z12
