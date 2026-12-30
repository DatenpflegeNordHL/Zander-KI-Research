/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM4Y

open Finset
namespace ZL.Acht.Mehr.G4
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem festTeil2 : synchron (zeug e6 2 eng) ((rep6.drop 134).take 67) ((zeugen.drop 134).take 67) = true :=
  (teile 33
    (teile 16
    (teile 8
    (teile 4
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))
    (teile 8
    (teile 4
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel))))
    (teile 17
    (teile 8
    (teile 4
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))
    (teile 8
    (teile 4
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))))
end ZL.Acht.Mehr.G4
