/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM2D

open Finset
namespace ZL.Acht.Mehr.G2
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form6Teil1 : synchron (passt q6 e6 rep6) (((erweitert rep5 neu6).take 432).drop 216) ((z6.take 432).drop 216) = true :=
  (teile 108
    (teile 54
    (teile 27
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel)))
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel))))
    (teile 27
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel)))
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel)))))
    (teile 54
    (teile 27
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel)))
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel))))
    (teile 27
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel)))
    (teile 13
    (teile 6
    (by decide +kernel)
    (by decide +kernel))
    (teile 7
    (by decide +kernel)
    (by decide +kernel))))))
end ZL.Acht.Mehr.G2
