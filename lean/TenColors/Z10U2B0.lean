/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p25_562 : Aus 10 25 5 6 2 :=
  .frei 1 [0, 49298, 924770, 8216, 478818, 324690, 483122, 479427, 540074, 567699, 603752, 629715, 627922, 543202, 552159, 524442, 465271, 470876, 313918, 470876, 0, 941753, 0, 0] (by decide +kernel)

end Kern.ZN.Z10
