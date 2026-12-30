/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM20Z

namespace Kern.ZN.M20
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem chk14 : ∀ r m, good 14 r m → enough 14 r m := allHere 14 (by decide +kernel)

end Kern.ZN.M20
