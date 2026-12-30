/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM2Y

open Finset
namespace ZL.Acht.Mehr.G2
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem festTeil3 : synchron (zeug e6 4 eng) ((rep6.drop 177).drop 88) ((zeugen.drop 177).drop 88) = true :=
  (teile 44
    (teile 22
    (teile 11
    (teile 5
    (by decide +kernel)
    (teile 3
    (by decide +kernel)
    (by decide +kernel)))
    (teile 5
    (by decide +kernel)
    (teile 3
    (by decide +kernel)
    (by decide +kernel))))
    (teile 11
    (teile 5
    (by decide +kernel)
    (teile 3
    (by decide +kernel)
    (by decide +kernel)))
    (teile 5
    (by decide +kernel)
    (teile 3
    (by decide +kernel)
    (by decide +kernel)))))
    (teile 22
    (teile 11
    (teile 5
    (by decide +kernel)
    (teile 3
    (by decide +kernel)
    (by decide +kernel)))
    (teile 5
    (by decide +kernel)
    (teile 3
    (by decide +kernel)
    (by decide +kernel))))
    (teile 11
    (teile 5
    (by decide +kernel)
    (teile 3
    (by decide +kernel)
    (by decide +kernel)))
    (teile 6
    (teile 3
    (by decide +kernel)
    (by decide +kernel))
    (teile 3
    (by decide +kernel)
    (by decide +kernel))))))
end ZL.Acht.Mehr.G2
