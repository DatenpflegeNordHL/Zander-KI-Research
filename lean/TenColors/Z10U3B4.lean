/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p15_888 : Aus 10 15 8 8 8 :=
  .frei 1 [0, 901902, 751285, 821741, 1102843, 599590, 825335, 790826, 612531, 917359, 996441, 662856, 1017290, 0] (by decide +kernel)

end Kern.ZN.Z10
