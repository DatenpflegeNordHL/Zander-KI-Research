/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLDaten5
import ExplicitBound.ZLTeile

open Finset
namespace ZL.Acht
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem form5 : neu5.toFinset ⊆ innen.powersetCard 2 ∧
    synchron (Zug.ok frei5 rep5) (erweitert rep4 neu5) zug5 = true := by
  refine ⟨by decide +kernel, teile 80 (by decide +kernel) (by decide +kernel)⟩

end ZL.Acht
