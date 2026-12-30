/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p21_676 : Aus 10 21 6 7 6 :=
  .frei 1 [0, 759529, 555555, 528811, 915359, 88135, 633950, 539191, 414850, 754339, 486065, 515453, 669558, 419748, 506596, 647760, 112134, 980636, 472327, 0] (by decide +kernel)

end Kern.ZN.Z10
