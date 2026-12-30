/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM4D

open Finset
namespace ZL.Acht.Mehr.G4
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form6Teil1 : synchron (passt q6 e6 rep6) ((erweitert rep5 neu6).drop 320) (z6.drop 320) = true :=
  (teile 160
    (teile 80
    (teile 40
    (teile 20
    (teile 10
    (by decide +kernel)
    (by decide +kernel))
    (teile 10
    (by decide +kernel)
    (by decide +kernel)))
    (teile 20
    (teile 10
    (by decide +kernel)
    (by decide +kernel))
    (teile 10
    (by decide +kernel)
    (by decide +kernel))))
    (teile 40
    (teile 20
    (teile 10
    (by decide +kernel)
    (by decide +kernel))
    (teile 10
    (by decide +kernel)
    (by decide +kernel)))
    (teile 20
    (teile 10
    (by decide +kernel)
    (by decide +kernel))
    (teile 10
    (by decide +kernel)
    (by decide +kernel)))))
    (teile 80
    (teile 40
    (teile 20
    (teile 10
    (by decide +kernel)
    (by decide +kernel))
    (teile 10
    (by decide +kernel)
    (by decide +kernel)))
    (teile 20
    (teile 10
    (by decide +kernel)
    (by decide +kernel))
    (teile 10
    (by decide +kernel)
    (by decide +kernel))))
    (teile 40
    (teile 20
    (teile 10
    (by decide +kernel)
    (by decide +kernel))
    (teile 10
    (by decide +kernel)
    (by decide +kernel)))
    (teile 20
    (teile 10
    (by decide +kernel)
    (by decide +kernel))
    (teile 10
    (by decide +kernel)
    (by decide +kernel))))))
end ZL.Acht.Mehr.G4
