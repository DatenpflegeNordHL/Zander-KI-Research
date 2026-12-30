/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLTeil32R0
import ExplicitBound.ZLTeil32R12
import ExplicitBound.ZLTeil32R24
import ExplicitBound.ZLTeil32R36
import ExplicitBound.ZLTeil32R48
import ExplicitBound.ZLTeil32R60
import ExplicitBound.ZLTeil32R72
import ExplicitBound.ZLTeil32R84
import ExplicitBound.ZLTeil32R96
import ExplicitBound.ZLTeil32R108
import ExplicitBound.ZLTeil65R0
import ExplicitBound.ZLTeil65R12
import ExplicitBound.ZLTeil65R24
import ExplicitBound.ZLTeil65R36
import ExplicitBound.ZLTeil65R48
import ExplicitBound.ZLTeil65R60
import ExplicitBound.ZLTeil65R72
import ExplicitBound.ZLTeil65R84
import ExplicitBound.ZLTeil65R96
import ExplicitBound.ZLTeil65R108

namespace ZL.Tafel
set_option maxRecDepth 8192

theorem zweiKleinOk : zweiKlein.Sechser 32 := by
  refine ⟨rfl,by decide,by decide,by decide,by decide,?_,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
  unfold alle
  rw [show List.range (zweiKlein.cap+1) = (List.range' 0 12) ++ ((List.range' 12 12) ++ ((List.range' 24 12) ++ ((List.range' 36 12) ++ ((List.range' 48 12) ++ ((List.range' 60 12) ++ ((List.range' 72 12) ++ ((List.range' 84 12) ++ ((List.range' 96 12) ++ ((List.range' 108 3)))))))))) by decide +kernel]
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨z32teil0,z32teil12,z32teil24,z32teil36,z32teil48,z32teil60,z32teil72,z32teil84,z32teil96,z32teil108⟩

theorem zweiGrossOk : zweiGross.Sechser 65 := by
  refine ⟨rfl,by decide,by decide,by decide,by decide,?_,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
  unfold alle
  rw [show List.range (zweiGross.cap+1) = (List.range' 0 12) ++ ((List.range' 12 12) ++ ((List.range' 24 12) ++ ((List.range' 36 12) ++ ((List.range' 48 12) ++ ((List.range' 60 12) ++ ((List.range' 72 12) ++ ((List.range' 84 12) ++ ((List.range' 96 12) ++ ((List.range' 108 3)))))))))) by decide +kernel]
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨z65teil0,z65teil12,z65teil24,z65teil36,z65teil48,z65teil60,z65teil72,z65teil84,z65teil96,z65teil108⟩

end ZL.Tafel
