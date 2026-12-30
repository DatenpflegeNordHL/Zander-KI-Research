/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p15_887 : Aus 10 15 8 8 7 :=
  .frei 1 [0, 725389, 1442142, 120898, 962867, 722510, 1026195, 1026195, 722510, 962867, 120898, 1442142, 725389, 0] (by decide +kernel)

end Kern.ZN.Z10
