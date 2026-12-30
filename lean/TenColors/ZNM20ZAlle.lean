/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM20Z0
import TenColors.ZNM20Z12
import TenColors.ZNM20Z13
import TenColors.ZNM20Z14
import TenColors.ZNM20Z15
import TenColors.ZNM20Z16
import TenColors.ZNM20Z17

namespace Kern.ZN.M20
theorem margin {q r m : ℕ} (h : good q r m) : enough q r m := by
  have a : q=0 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 := by unfold good at h;omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact chk0 r m h
  · exact chk12 r m h
  · exact chk13 r m h
  · exact chk14 r m h
  · exact chk15 r m h
  · exact chk16 r m h
  · exact chk17 r m h

end Kern.ZN.M20
