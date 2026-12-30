/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Tactic.IntervalCases
import TenColors.ZNZ12Max2
import TenColors.ZNZ12Max3
import TenColors.ZNZ12Max4
import TenColors.ZNZ12Max5
import TenColors.ZNZ12Max6
import TenColors.ZNZ12Max7
import TenColors.ZNZ12Max8
import TenColors.ZNZ12Max9

namespace Kern.ZN.Z12
set_option maxHeartbeats 3000000
theorem all_good (n k : ℕ) (lk : 2 ≤ k) (uk : k ≤ 9) (ln : k ≤ n) (un : n ≤ k+2) :
    good n k = true := by
  interval_cases k <;> interval_cases n
  · exact good2_2
  · exact good3_2
  · exact good4_2
  · exact good3_3
  · exact good4_3
  · exact good5_3
  · exact good4_4
  · exact good5_4
  · exact good6_4
  · exact good5_5
  · exact good6_5
  · exact good7_5
  · exact good6_6
  · exact good7_6
  · exact good8_6
  · exact good7_7
  · exact good8_7
  · exact good9_7
  · exact good8_8
  · exact good9_8
  · exact good10_8
  · exact good9_9
  · exact good10_9
  · exact good11_9
end Kern.ZN.Z12
