/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM5D

open Finset
namespace ZL.Acht.Mehr.G5
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form5Teil0 : synchron (passt q5 e5 rep5) (erweitert rep4 neu5) z5 = true :=
  (teile 16
    (teile 8
    (by decide +kernel)
    (by decide +kernel))
    (teile 8
    (by decide +kernel)
    (by decide +kernel)))
end ZL.Acht.Mehr.G5
