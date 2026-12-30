/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p23_666 : Aus 10 23 6 6 6 :=
  .frei 1 [0, 663577, 460105, 451189, 870077, 75198, 585435, 475582, 317783, 651380, 449674, 449674, 651380, 317783, 475582, 585435, 75198, 870077, 451189, 460105, 663577, 0] (by decide +kernel)

end Kern.ZN.Z10
