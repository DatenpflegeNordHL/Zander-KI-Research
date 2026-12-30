/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p31_440 : Aus 10 31 4 4 0 :=
  .frei 1 [0, 6560, 706286, 1093, 355330, 237615, 355902, 351939, 396654, 417694, 442436, 461949, 455344, 413026, 403108, 393233, 416318, 452052, 461949, 442436, 417694, 396654, 351939, 355902, 237615, 355330, 1093, 706286, 6560, 0] (by decide +kernel)

end Kern.ZN.Z10
