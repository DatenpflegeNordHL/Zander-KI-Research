/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Tabelle

namespace Kern.ZN.Z10.Tafel
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem beleg : schwelle kanten kanten 7 &&& vereint kanten zeugen = schwelle kanten kanten 7 := by
  decide +kernel
end Kern.ZN.Z10.Tafel
