/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p21_674 : Aus 10 21 6 7 4 :=
  .frei 1 [0, 225218, 1144788, 37536, 647466, 456669, 667128, 654586, 759902, 782298, 600498, 662133, 587426, 594504, 396336, 594504, 0, 1189008, 0, 0] (by decide +kernel)

end Kern.ZN.Z10
