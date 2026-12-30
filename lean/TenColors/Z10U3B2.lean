/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p17_787 : Aus 10 17 7 8 7 :=
  .frei 1 [0, 882307, 1038480, 555669, 1045822, 151827, 708134, 680385, 869636, 819949, 648328, 699853, 272639, 945178, 681792, 0] (by decide +kernel)

end Kern.ZN.Z10
