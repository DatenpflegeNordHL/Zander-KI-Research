/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLSechsBasis

namespace ZL.Tafel
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem z65teil72 : (List.range' 72 12).all (zweiGross.regel 65) := by decide +kernel
end ZL.Tafel
