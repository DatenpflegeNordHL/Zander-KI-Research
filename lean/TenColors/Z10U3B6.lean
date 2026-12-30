/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p19_775 : Aus 10 19 7 7 5 :=
  .frei 1 [0, 63930, 1431477, 10655, 737048, 498469, 742630, 653839, 859463, 868589, 660337, 740971, 496835, 736263, 8990, 1436567, 53938, 0] (by decide +kernel)

end Kern.ZN.Z10
