/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM2P6B0
import ExplicitBound.ZLM2P6B1
import ExplicitBound.ZLM2P6B2
import ExplicitBound.ZLM2P6B3

open Finset
namespace ZL.Acht.Mehr.G2
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form6 : synchron (passt q6 e6 rep6) (erweitert rep5 neu6) z6 = true :=
  (teile 432
    (teile 216
    form6Teil0
    form6Teil1)
    (teile 216
    form6Teil2
    form6Teil3))

end ZL.Acht.Mehr.G2
