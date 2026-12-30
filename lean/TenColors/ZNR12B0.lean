/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR12B

namespace Kern.ZN.Wort.r12b
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem case00 : test s E [4, 5, 7, 9] (fun i => if i = 3 then 0 else if i = 2 then 0 else 0) = true := by
  decide +kernel
theorem case01 : test s E [4, 5, 7, 9] (fun i => if i = 3 then 1 else if i = 2 then 0 else 0) = true := by
  decide +kernel
theorem case02 : test s E [4, 5, 7, 9] (fun i => if i = 3 then 2 else if i = 2 then 0 else 0) = true := by
  decide +kernel
theorem case0 : test s E [3, 4, 5, 7, 9] (fun i => if i = 2 then 0 else 0) = true := by
  apply nextLetter
  · exact case00
  · exact case01
  · exact case02
end Kern.ZN.Wort.r12b
