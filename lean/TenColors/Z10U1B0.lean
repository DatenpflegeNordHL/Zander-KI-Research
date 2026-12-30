/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem p27_551 : Aus 10 27 5 5 1 :=
  .frei 1 [0, 22766, 831878, 3794, 423528, 284881, 425515, 421399, 474841, 500204, 529892, 534149, 581788, 581352, 511090, 523806, 494543, 469719, 416722, 421743, 281162, 421743, 0, 843485, 0, 0] (by decide +kernel)

end Kern.ZN.Z10
