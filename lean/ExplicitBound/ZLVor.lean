/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLFolgen
import ExplicitBound.ZLVorwahl

open Finset
namespace ZL.Zahl
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {U W : Finset (Fin d)} {x : Fin d} {a : Fin k}

theorem vor (m : Minimal B c P L) (g : Gebiet klein c L U)
    (ex : Ausschluss c U 18 3) : GrenzeVor c U 3 16882 := by
  apply davor ex
  intro x y a b W red blue ab xy h
  have z0 := start_drei c b W
  have z1 := z0.schritt (n := 377) (vorwahl m g red blue ab xy h
    (ρ := (246582652497/250000000000)) ⟨t178, 274590/10000, by decide +kernel⟩ (by decide +kernel))
  have z2 := z1.schritt (n := 850) (vorwahl m g red blue ab xy h
    (ρ := (110711043543/200000000000)) ⟨t129, 371651/10000, by decide +kernel⟩ (by decide +kernel))
  have z3 := z2.schritt (n := 1416) (vorwahl m g red blue ab xy h
    (ρ := (397813189823/1000000000000)) ⟨t151, 497795/10000, by decide +kernel⟩ (by decide +kernel))
  have z4 := z3.schritt (n := 2061) (vorwahl m g red blue ab xy h
    (ρ := (311783102193/1000000000000)) ⟨t104, 556012/10000, by decide +kernel⟩ (by decide +kernel))
  have z5 := z4.schritt (n := 2785) (vorwahl m g red blue ab xy h
    (ρ := (25909082323/100000000000)) ⟨t80, 618819/10000, by decide +kernel⟩ (by decide +kernel))
  have z6 := z5.schritt (n := 3581) (vorwahl m g red blue ab xy h
    (ρ := (55404881003/250000000000)) ⟨t79, 701703/10000, by decide +kernel⟩ (by decide +kernel))
  have z7 := z6.schritt (n := 4449) (vorwahl m g red blue ab xy h
    (ρ := (7782341311/40000000000)) ⟨t55, 745737/10000, by decide +kernel⟩ (by decide +kernel))
  have z8 := z7.schritt (n := 5390) (vorwahl m g red blue ab xy h
    (ρ := (87041220777/500000000000)) ⟨t78, 860886/10000, by decide +kernel⟩ (by decide +kernel))
  have z9 := z8.schritt (n := 6401) (vorwahl m g red blue ab xy h
    (ρ := (157587624931/1000000000000)) ⟨t54, 894497/10000, by decide +kernel⟩ (by decide +kernel))
  have z10 := z9.schritt (n := 7480) (vorwahl m g red blue ab xy h
    (ρ := (14393317529/100000000000)) ⟨t77, 1014149/10000, by decide +kernel⟩ (by decide +kernel))
  have z11 := z10.schritt (n := 8626) (vorwahl m g red blue ab xy h
    (ρ := (132569274033/1000000000000)) ⟨t53, 1038388/10000, by decide +kernel⟩ (by decide +kernel))
  have z12 := z11.schritt (n := 9842) (vorwahl m g red blue ab xy h
    (ρ := (61673663847/500000000000)) ⟨t53, 1109166/10000, by decide +kernel⟩ (by decide +kernel))
  have z13 := z12.schritt (n := 11123) (vorwahl m g red blue ab xy h
    (ρ := (57470329703/500000000000)) ⟨t29, 1118631/10000, by decide +kernel⟩ (by decide +kernel))
  have z14 := z13.schritt (n := 12465) (vorwahl m g red blue ab xy h
    (ρ := (1343215429/12500000000)) ⟨t52, 1248248/10000, by decide +kernel⟩ (by decide +kernel))
  have z15 := z14.schritt (n := 13875) (vorwahl m g red blue ab xy h
    (ρ := (12677484751/125000000000)) ⟨t52, 1316956/10000, by decide +kernel⟩ (by decide +kernel))
  have z16 := z15.schritt (n := 15350) (vorwahl m g red blue ab xy h
    (ρ := (95907711687/1000000000000)) ⟨t28, 1314106/10000, by decide +kernel⟩ (by decide +kernel))
  have z17 := z16.schritt (n := 16883) (vorwahl m g red blue ab xy h
    (ρ := (45328549943/500000000000)) ⟨t51, 1452712/10000, by decide +kernel⟩ (by decide +kernel))
  exact z17

end ZL.Zahl
