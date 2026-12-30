/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM0D

open Finset
namespace ZL.Acht.Mehr.G0
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form6Teil1 : synchron (passt q6 e6 rep6) ((erweitert rep5 neu6).drop 288) (z6.drop 288) = true :=
  (teile 144
    (teile 72
    (teile 36
    (teile 18
    (teile 9
    (by decide +kernel)
    (by decide +kernel))
    (teile 9
    (by decide +kernel)
    (by decide +kernel)))
    (teile 18
    (teile 9
    (by decide +kernel)
    (by decide +kernel))
    (teile 9
    (by decide +kernel)
    (by decide +kernel))))
    (teile 36
    (teile 18
    (teile 9
    (by decide +kernel)
    (by decide +kernel))
    (teile 9
    (by decide +kernel)
    (by decide +kernel)))
    (teile 18
    (teile 9
    (by decide +kernel)
    (by decide +kernel))
    (teile 9
    (by decide +kernel)
    (by decide +kernel)))))
    (teile 72
    (teile 36
    (teile 18
    (teile 9
    (by decide +kernel)
    (by decide +kernel))
    (teile 9
    (by decide +kernel)
    (by decide +kernel)))
    (teile 18
    (teile 9
    (by decide +kernel)
    (by decide +kernel))
    (teile 9
    (by decide +kernel)
    (by decide +kernel))))
    (teile 36
    (teile 18
    (teile 9
    (by decide +kernel)
    (by decide +kernel))
    (teile 9
    (by decide +kernel)
    (by decide +kernel)))
    (teile 18
    (teile 9
    (by decide +kernel)
    (by decide +kernel))
    (teile 9
    (by decide +kernel)
    (by decide +kernel))))))
end ZL.Acht.Mehr.G0
