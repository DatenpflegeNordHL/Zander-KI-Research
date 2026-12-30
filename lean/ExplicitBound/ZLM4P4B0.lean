/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM4D

open Finset
namespace ZL.Acht.Mehr.G4
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem form4Teil0 : synchron (passt q4 e4 rep4) (erweitert rep3 neu4) z4 = true :=
  (by decide +kernel)
end ZL.Acht.Mehr.G4
