/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Rest7
import SevenColors.Gemeinsam
import SevenColors.Anker4
import SevenColors.Lokal17

/-! A(6,3), A(7,4) and A(6,2) with every hypothesis discharged.  A(7,3) and A(7,2) depend on
`Lokal25`, the exclusion of the local three-colour system on 25 points, which follows from
`Lokal17`.  Neither local exclusion is proved here. -/

namespace Kern

/-- A(6,3). -/
theorem anker63voll : Anker 6 3 21 := anker63 sechs18voll

/-- A(7,4). -/
theorem anker74voll : Anker 7 4 23 := anker74 sieben20voll

/-- A(6,2). -/
theorem anker62 : Anker 6 2 23 := Anker.zwei (q := 4) le_rfl anker63voll anker52 vier16

/-- A(7,2), only under the local exclusion. -/
theorem anker72 (lokal : Lokal25) : Anker 7 2 27 :=
  Anker.zwei (q := 5) (by omega) (anker73_25 lokal anker74voll anker63voll) anker62 fuenf20

end Kern
