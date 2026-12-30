/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM3Y

open Finset
namespace ZL.Acht.Mehr.G3
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem festTeil2 : synchron (zeug e6 6 eng) ((rep6.drop 242).take 121) ((zeugen.drop 242).take 121) = true :=
  (teile 60
    (teile 30
    (teile 15
    (teile 7
    (teile 3
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))
    (teile 7
    (teile 3
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel))))
    (teile 15
    (teile 7
    (teile 3
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))
    (teile 7
    (teile 3
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))))
    (teile 30
    (teile 15
    (teile 7
    (teile 3
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel)))
    (teile 7
    (teile 3
    (by decide +kernel)
    (by decide +kernel))
    (teile 4
    (by decide +kernel)
    (by decide +kernel))))
    (teile 15
    (teile 7
    (teile 3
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
    (by decide +kernel))))))
end ZL.Acht.Mehr.G3
