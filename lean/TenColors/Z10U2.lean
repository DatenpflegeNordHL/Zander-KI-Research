/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Kinder
import TenColors.Z10U2B0
import TenColors.Z10U3

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open Kind in
theorem p27_552 : Aus 10 27 5 5 2 :=
  D3 (d := 25) (s := 2) (by decide) (by decide) (by decide)
    ⟨fun _ => p25_563.dual,fun _ => p25_562.dual⟩
    ⟨fun _ => p22_2_2_2_3,fun _ => p22_1_3_3_2⟩
    ⟨fun _ => pad p20_2_1_2_4,fun _ => pad p20_1_2_3_3⟩
    ⟨fun _ => p18_2_0_2_3,fun _ => p18_1_1_3_2⟩

theorem p23_575 : Aus 10 23 5 7 5 :=
  D0 (d := 21) (by decide) (by decide) (by decide) (by decide)
    ⟨fun _ => p21_676, fun _ => p21_675⟩

theorem p23_574 : Aus 10 23 5 7 4 :=
  D1 (d := 21) (by decide) (by decide) (by decide)
    ⟨fun _ => p21_675, fun _ => p21_674⟩
    ⟨fun _ => pad (p19_686), fun _ => pad (p19_685)⟩

theorem p29_452 : Aus 10 29 4 5 2 :=
  D2 (d := 27) (by decide) (by decide) 3 (by decide)
    ⟨fun _ => p27_553, fun _ => p27_552⟩
    ⟨fun _ => pad (p25_564), fun _ => pad (p25_563)⟩
    ⟨fun _ => pad (pad (p23_575)), fun _ => pad (pad (p23_574))⟩

theorem p31_442 : Aus 10 31 4 4 2 :=
  D2 (d := 29) (by decide) (by decide) 3 (by decide)
    ⟨fun _ => (p29_453).dual, fun _ => (p29_452).dual⟩
    ⟨fun _ => pad (p27_554), fun _ => pad (p27_553)⟩
    ⟨fun _ => pad (pad (p25_565)), fun _ => pad (pad (p25_564))⟩

end Kern.ZN.Z10
