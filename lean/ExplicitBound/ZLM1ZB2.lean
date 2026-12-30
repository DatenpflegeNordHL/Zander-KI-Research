/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM1Y

open Finset
namespace ZL.Acht.Mehr.G1
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem festTeil2 : synchron (zeug e6 11 eng) ((rep6.drop 144).take 72) ((zeugen.drop 144).take 72) = true :=
  (teile 36
    (teile 18
    (teile 9
    (teile 4
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))
    (teile 9
    (teile 4
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel))))
    (teile 18
    (teile 9
    (teile 4
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))
    (teile 9
    (teile 4
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))))
end ZL.Acht.Mehr.G1
