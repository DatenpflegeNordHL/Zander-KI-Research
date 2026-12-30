/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM1D

open Finset
namespace ZL.Acht.Mehr.G1
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form6Teil0 : synchron (passt q6 e6 rep6) (((erweitert rep5 neu6).take 592).take 296) ((z6.take 592).take 296) = true :=
  (teile 148
    (teile 74
    (teile 37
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
    (teile 37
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
    (teile 74
    (teile 37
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
    (teile 37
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
end ZL.Acht.Mehr.G1
