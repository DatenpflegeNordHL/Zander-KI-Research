/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p19_685 : Aus 10 19 6 8 5 :=
  .frei 1 [0, 640118, 950931, 345770, 688838, 689739, 825897, 812102, 713382, 713030, 632581, 640202, 426802, 640202, 0, 1280405, 0, 0] (by decide +kernel)

end Kern.ZN.Z10
