/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR12A

namespace Kern.ZN.Wort.r12a
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem case200 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 0 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case201 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 0 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case202 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 0 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case203 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 0 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case210 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 1 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case211 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 1 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case212 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 1 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case213 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 1 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case220 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 2 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case221 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 2 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case222 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 2 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case223 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 2 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case230 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 3 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case231 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 3 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case232 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 3 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case233 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 3 else if i = 3 then 2 else 0) = true := by
  decide +kernel
theorem case20 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 0 else if i = 3 then 2 else 0) = true := by
  apply nextLetter
  · exact case200
  · exact case201
  · exact case202
  · exact case203
theorem case21 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 1 else if i = 3 then 2 else 0) = true := by
  apply nextLetter
  · exact case210
  · exact case211
  · exact case212
  · exact case213
theorem case22 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 2 else if i = 3 then 2 else 0) = true := by
  apply nextLetter
  · exact case220
  · exact case221
  · exact case222
  · exact case223
theorem case23 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 3 else if i = 3 then 2 else 0) = true := by
  apply nextLetter
  · exact case230
  · exact case231
  · exact case232
  · exact case233
theorem case2 : test s E [4, 5, 6, 7, 9] (fun i => if i = 3 then 2 else 0) = true := by
  apply nextLetter
  · exact case20
  · exact case21
  · exact case22
  · exact case23
end Kern.ZN.Wort.r12a
