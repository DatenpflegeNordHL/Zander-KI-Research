/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLDirektDaten

namespace ZL.Acht
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem direktTestOk : synchron direktTest rep6 zeugen = true := by
  exact (teile 39
    (teile 20
    (teile 10
    (teile 5
    (by decide +kernel)
    (by decide +kernel))
    (teile 5
    (by decide +kernel)
    (by decide +kernel)))
    (teile 10
    (teile 5
    (by decide +kernel)
    (by decide +kernel))
    (teile 5
    (by decide +kernel)
    (by decide +kernel))))
    (teile 20
    (teile 10
    (teile 5
    (by decide +kernel)
    (by decide +kernel))
    (teile 5
    (by decide +kernel)
    (by decide +kernel)))
    (teile 10
    (teile 5
    (by decide +kernel)
    (by decide +kernel))
    (teile 5
    (by decide +kernel)
    (by decide +kernel)))))
end ZL.Acht
