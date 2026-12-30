/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR12A

namespace Kern.ZN.Wort.r12a
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem case000 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 0 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case001 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 0 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case002 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 0 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case003 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 0 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case010 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 1 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case011 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 1 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case012 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 1 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case013 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 1 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case020 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 2 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case021 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 2 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case022 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 2 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case023 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 2 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case030 : test s E [6, 7, 9] (fun i => if i = 5 then 0 else if i = 4 then 3 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case031 : test s E [6, 7, 9] (fun i => if i = 5 then 1 else if i = 4 then 3 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case032 : test s E [6, 7, 9] (fun i => if i = 5 then 2 else if i = 4 then 3 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case033 : test s E [6, 7, 9] (fun i => if i = 5 then 3 else if i = 4 then 3 else if i = 3 then 0 else 0) = true := by
  decide +kernel
theorem case00 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 0 else if i = 3 then 0 else 0) = true := by
  apply nextLetter
  · exact case000
  · exact case001
  · exact case002
  · exact case003
theorem case01 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 1 else if i = 3 then 0 else 0) = true := by
  apply nextLetter
  · exact case010
  · exact case011
  · exact case012
  · exact case013
theorem case02 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 2 else if i = 3 then 0 else 0) = true := by
  apply nextLetter
  · exact case020
  · exact case021
  · exact case022
  · exact case023
theorem case03 : test s E [5, 6, 7, 9] (fun i => if i = 4 then 3 else if i = 3 then 0 else 0) = true := by
  apply nextLetter
  · exact case030
  · exact case031
  · exact case032
  · exact case033
theorem case0 : test s E [4, 5, 6, 7, 9] (fun i => if i = 3 then 0 else 0) = true := by
  apply nextLetter
  · exact case00
  · exact case01
  · exact case02
  · exact case03
end Kern.ZN.Wort.r12a
