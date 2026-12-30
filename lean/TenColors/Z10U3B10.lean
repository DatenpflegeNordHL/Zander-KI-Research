/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p19_686 : Aus 10 19 6 8 6 :=
  .frei 1 [0, 925749, 827161, 840592, 723806, 140099, 642100, 575503, 786309, 746838, 662575, 670558, 447038, 670558, 0, 1341115, 0, 0] (by decide +kernel)

end Kern.ZN.Z10
