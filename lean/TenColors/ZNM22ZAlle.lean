/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM22Z0
import TenColors.ZNM22Z1
import TenColors.ZNM22Z2
import TenColors.ZNM22Z3
import TenColors.ZNM22Z4

namespace Kern.ZN.M22
theorem tabs (s : S) : correct s ∧ ∀ t : S, enough s t := by
  fin_cases s
  · exact tab0
  · exact tab1
  · exact tab2
  · exact tab3
  · exact tab4
  · exact tab5
  · exact tab6
  · exact tab7
  · exact tab8
  · exact tab9
  · exact tab10
  · exact tab11
  · exact tab12
theorem margin (s t : S) : enough s t := (tabs s).2 t
theorem check (s : S) : correct s := (tabs s).1
end Kern.ZN.M22
