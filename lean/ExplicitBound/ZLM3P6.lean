/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM3P6B0
import ExplicitBound.ZLM3P6B1
import ExplicitBound.ZLM3P6B2
import ExplicitBound.ZLM3P6B3
import ExplicitBound.ZLM3P6B4
import ExplicitBound.ZLM3P6B5
import ExplicitBound.ZLM3P6B6
import ExplicitBound.ZLM3P6B7

open Finset
namespace ZL.Acht.Mehr.G3
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form6 : synchron (passt q6 e6 rep6) (erweitert rep5 neu6) z6 = true :=
  (teile 768
    (teile 384
    (teile 192
    form6Teil0
    form6Teil1)
    (teile 192
    form6Teil2
    form6Teil3))
    (teile 384
    (teile 192
    form6Teil4
    form6Teil5)
    (teile 192
    form6Teil6
    form6Teil7)))

end ZL.Acht.Mehr.G3
