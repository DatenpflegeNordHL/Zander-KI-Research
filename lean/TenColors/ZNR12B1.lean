/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR12B

namespace Kern.ZN.Wort.r12b
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem case10 : test s E [4, 5, 7, 9] (fun i => if i = 3 then 0 else if i = 2 then 1 else 0) = true := by
  decide +kernel
theorem case11 : test s E [4, 5, 7, 9] (fun i => if i = 3 then 1 else if i = 2 then 1 else 0) = true := by
  decide +kernel
theorem case12 : test s E [4, 5, 7, 9] (fun i => if i = 3 then 2 else if i = 2 then 1 else 0) = true := by
  decide +kernel
theorem case1 : test s E [3, 4, 5, 7, 9] (fun i => if i = 2 then 1 else 0) = true := by
  apply nextLetter
  · exact case10
  · exact case11
  · exact case12
end Kern.ZN.Wort.r12b
