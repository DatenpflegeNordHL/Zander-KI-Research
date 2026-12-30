/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM3D

open Finset
namespace ZL.Acht.Mehr.G3
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form5Teil0 : synchron (passt q5 e5 rep5) (erweitert rep4 neu5) z5 = true :=
  (teile 48
    (teile 24
    (teile 12
    (by decide +kernel)
    (by decide +kernel))
    (teile 12
    (by decide +kernel)
    (by decide +kernel)))
    (teile 24
    (teile 12
    (by decide +kernel)
    (by decide +kernel))
    (teile 12
    (by decide +kernel)
    (by decide +kernel))))
end ZL.Acht.Mehr.G3
