/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR12A

namespace Kern.ZN.Wort.r12a
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem case300 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 0 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case301 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 0 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case302 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 0 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case303 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 0 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case310 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 1 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case311 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 1 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case312 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 1 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case313 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 1 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case320 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 2 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case321 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 2 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case322 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 2 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case323 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 2 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case330 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 3 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case331 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 3 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case332 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 3 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case333 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 3 else if i = 3 then 3 else 0) = true := by
  decide +kernel
theorem case30 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 0 else if i = 3 then 3 else 0) = true := by
  apply nextLetter
  · exact case300
  · exact case301
  · exact case302
  · exact case303
theorem case31 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 1 else if i = 3 then 3 else 0) = true := by
  apply nextLetter
  · exact case310
  · exact case311
  · exact case312
  · exact case313
theorem case32 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 2 else if i = 3 then 3 else 0) = true := by
  apply nextLetter
  · exact case320
  · exact case321
  · exact case322
  · exact case323
theorem case33 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 3 else if i = 3 then 3 else 0) = true := by
  apply nextLetter
  · exact case330
  · exact case331
  · exact case332
  · exact case333
theorem case3 : test s E [4, 5, 6, 7, 9] (fun i => if i = 3 then 3 else 0) = true := by
  apply nextLetter
  · exact case30
  · exact case31
  · exact case32
  · exact case33
end Kern.ZN.Wort.r12a
