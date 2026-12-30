/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR12A

namespace Kern.ZN.Wort.r12a
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem case100 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 0 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case101 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 0 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case102 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 0 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case103 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 0 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case110 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 1 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case111 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 1 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case112 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 1 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case113 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 1 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case120 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 2 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case121 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 2 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case122 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 2 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case123 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 2 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case130 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 3 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case131 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 3 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case132 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 3 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case133 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 3 else if i = 3 then 1 else 0) = true := by
  decide +kernel
theorem case10 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 0 else if i = 3 then 1 else 0) = true := by
  apply nextLetter
  · exact case100
  · exact case101
  · exact case102
  · exact case103
theorem case11 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 1 else if i = 3 then 1 else 0) = true := by
  apply nextLetter
  · exact case110
  · exact case111
  · exact case112
  · exact case113
theorem case12 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 2 else if i = 3 then 1 else 0) = true := by
  apply nextLetter
  · exact case120
  · exact case121
  · exact case122
  · exact case123
theorem case13 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 3 else if i = 3 then 1 else 0) = true := by
  apply nextLetter
  · exact case130
  · exact case131
  · exact case132
  · exact case133
theorem case1 : test s E [4, 5, 6, 7, 9] (fun i => if i = 3 then 1 else 0) = true := by
  apply nextLetter
  · exact case10
  · exact case11
  · exact case12
  · exact case13
end Kern.ZN.Wort.r12a
