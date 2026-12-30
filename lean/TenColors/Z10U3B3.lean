/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p17_786 : Aus 10 17 7 8 6 :=
  .frei 1 [0, 661100, 1297314, 110183, 869024, 620712, 949663, 916365, 782917, 812726, 541817, 812726, 0, 1625452, 0, 0] (by decide +kernel)

end Kern.ZN.Z10
