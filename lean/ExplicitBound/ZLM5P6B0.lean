/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM5D

open Finset
namespace ZL.Acht.Mehr.G5
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form6Teil0 : synchron (passt q6 e6 rep6) ((erweitert rep5 neu6).take 208) (z6.take 208) = true :=
  (teile 104
    (teile 52
    (teile 26
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 6
    (by decide +kernel)
    (by decide +kernel)))
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 6
    (by decide +kernel)
    (by decide +kernel))))
    (teile 26
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 6
    (by decide +kernel)
    (by decide +kernel)))
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 6
    (by decide +kernel)
    (by decide +kernel)))))
    (teile 52
    (teile 26
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 6
    (by decide +kernel)
    (by decide +kernel)))
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 6
    (by decide +kernel)
    (by decide +kernel))))
    (teile 26
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 6
    (by decide +kernel)
    (by decide +kernel)))
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 6
    (by decide +kernel)
    (by decide +kernel))))))
end ZL.Acht.Mehr.G5
