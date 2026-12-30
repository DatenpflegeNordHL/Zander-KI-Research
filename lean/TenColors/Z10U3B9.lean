/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p23_663 : Aus 10 23 6 6 3 :=
  .frei 1 [0, 22456, 1074377, 3743, 544674, 365611, 546634, 541064, 609726, 586316, 705711, 704022, 584363, 610180, 541478, 546969, 365941, 544832, 4080, 1073346, 24478, 0] (by decide +kernel)

end Kern.ZN.Z10
