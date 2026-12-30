/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p19_777 : Aus 10 19 7 7 7 :=
  .frei 1 [0, 741797, 879356, 538007, 868148, 89668, 613409, 517628, 751987, 751987, 517628, 613409, 89668, 868148, 538007, 879356, 741797, 0] (by decide +kernel)

end Kern.ZN.Z10
