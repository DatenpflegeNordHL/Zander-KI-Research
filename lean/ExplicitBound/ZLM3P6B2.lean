/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM3D

open Finset
namespace ZL.Acht.Mehr.G3
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form6Teil2 : synchron (passt q6 e6 rep6) ((((erweitert rep5 neu6).take 768).drop 384).take 192) (((z6.take 768).drop 384).take 192) = true :=
  (teile 96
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
    (by decide +kernel)))))
end ZL.Acht.Mehr.G3
