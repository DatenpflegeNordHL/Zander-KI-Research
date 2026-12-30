/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM1D

open Finset
namespace ZL.Acht.Mehr.G1
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form5Teil0 : synchron (passt q5 e5 rep5) (erweitert rep4 neu5) z5 = true :=
  (teile 56
    (teile 28
    (teile 14
    (teile 7
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel)))
    (teile 14
    (teile 7
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel))))
    (teile 28
    (teile 14
    (teile 7
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel)))
    (teile 14
    (teile 7
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel)))))
end ZL.Acht.Mehr.G1
