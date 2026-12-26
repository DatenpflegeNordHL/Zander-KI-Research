/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Zwanzig
import SevenColors.Elfer3

/-! A(6,3) and A(7,4) from the exclusions (18,3,3) with six and (20,4,3) with seven colours. -/

namespace Kern

theorem anker63 (h : ∀ s, Aus 6 18 3 3 s) : Anker 6 3 21 := fun _ _ _ _ st hP hL =>
  blau63 st hP hL (st.einer_oben (m := 13) (p := 4) le_rfl hP (by rw [hL]; exact h)
    (by rw [hL]; exact fuenf16) (by rw [hL]; exact anker43))

theorem anker74 (h : ∀ s, Aus 7 20 4 3 s) : Anker 7 4 23 := fun _ _ _ _ st hP hL =>
  blau74 st hP hL (st.einer_oben (m := 15) (p := 5) (by omega) hP (by rw [hL]; exact h)
    (by rw [hL]; exact sechs18) (by rw [hL]; exact anker54))

end Kern
