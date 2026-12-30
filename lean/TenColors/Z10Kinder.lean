/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Neun

open Finset
namespace Kern.ZN.Z10.Kind
set_option maxHeartbeats 6000000

theorem p12_0_1_2_6 : Aus 9 12 7 8 6 :=
    zwoelfA
theorem p12_1_0_1_7 : Aus 9 12 7 8 7 :=
    zwoelfB
theorem p14_1_1_1_6 : Aus 9 14 7 7 6 :=
    innen (d := 12)
      ⟨fun _ => p12_1_0_1_7.dual, fun _ => p12_0_1_2_6.dual⟩
      G14.result
theorem p16_1_1_2_5 : Aus 9 16 6 7 5 :=
    g16 p14_1_1_1_6
theorem p16_2_0_1_6 : Aus 9 16 6 7 6 :=
    D0 (d := 14) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => p14_2_0_0_7, fun _ => p14_1_1_1_6⟩
theorem p18_1_1_3_2 : Aus 7 18 3 5 2 :=
    D1 (d := 16) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad (pad p16_1_1_2_5)), fun _ => p16_0_2_3_2⟩
      ⟨fun _ => p14_1_0_2_3, fun _ => p14_0_1_3_2⟩
theorem p18_1_2_2_4 : Aus 9 18 6 6 4 :=
    innen (d := 16)
      ⟨fun _ => p16_1_1_2_5.dual, fun _ => p16_0_2_3_4.dual⟩
      (R18.result ⟨fun _ => pad p14_1_1_1_6,fun _ => pad k14⟩)
theorem p18_2_0_2_3 : Aus 7 18 3 5 3 :=
    D0 (d := 16) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad (pad p16_2_0_1_6)), fun _ => (pad (pad p16_1_1_2_5))⟩
theorem p18_2_1_1_5 : Aus 9 18 6 6 5 :=
    D1 (d := 16) (by decide) (by decide) (by decide)
      ⟨fun _ => p16_2_0_1_6.dual, fun _ => p16_1_1_2_5.dual⟩
      ⟨fun _ => p14_2_0_0_6, fun _ => (pad p14_1_1_1_6)⟩
theorem p20_1_2_3_3 : Aus 9 20 5 6 3 :=
    D2 (d := 18) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p18_1_2_2_4, fun _ => p18_0_3_3_3⟩
      ⟨fun _ => (pad p16_1_1_2_5), fun _ => p16_0_2_3_3⟩
      ⟨fun _ => p14_1_0_2_4, fun _ => p14_0_1_3_3⟩
theorem p20_2_1_2_4 : Aus 9 20 5 6 4 :=
    D1 (d := 18) (by decide) (by decide) (by decide)
      ⟨fun _ => p18_2_1_1_5, fun _ => p18_1_2_2_4⟩
      ⟨fun _ => (pad p16_2_0_1_6), fun _ => (pad p16_1_1_2_5)⟩
theorem p22_1_3_3_2 : Aus 9 22 5 5 2 :=
    innen (d := 20)
      ⟨fun _ => p20_1_2_3_3.dual, fun _ => p20_0_3_4_2.dual⟩
      (R22.result
        ⟨fun _ => (pad p18_1_2_2_4), fun _ => p18_0_3_3_2⟩
        ⟨fun _ => (pad (pad p16_1_1_2_5)), fun _ => p16_0_2_3_2⟩)
theorem p22_2_2_2_3 : Aus 9 22 5 5 3 :=
    D2 (d := 20) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p20_2_1_2_4.dual, fun _ => p20_1_2_3_3.dual⟩
      ⟨fun _ => (pad p18_2_1_1_5), fun _ => (pad p18_1_2_2_4)⟩
      ⟨fun _ => (pad (pad p16_2_0_1_6)), fun _ => (pad (pad p16_1_1_2_5))⟩
theorem p24_1_3_4_1 : Aus 9 24 4 5 1 :=
    k24
theorem p24_2_2_3_2 : Aus 9 24 4 5 2 :=
    D2 (d := 22) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p22_2_2_2_3, fun _ => p22_1_3_3_2⟩
      ⟨fun _ => (pad p20_2_1_2_4), fun _ => (pad p20_1_2_3_3)⟩
      ⟨fun _ => p18_2_0_2_3, fun _ => p18_1_1_3_2⟩
theorem v1 : Aus 8 22 3 5 1 :=
  D2 (d := 20) (by decide) (by decide) 2 (by decide)
    ⟨fun _ => pad p20_1_2_3_3,fun _ => p20_0_3_4_1⟩
    ⟨fun _ => p18_1_1_3_2,fun _ => p18_0_2_4_1⟩
    ⟨fun _ => V28.small16_2,fun _ => V28.small16_1⟩
theorem v2 : Aus 8 22 3 5 2 :=
  D1 (d := 20) (by decide) (by decide) (by decide)
    ⟨fun _ => pad p20_2_1_2_4,fun _ => pad p20_1_2_3_3⟩
    ⟨fun _ => p18_2_0_2_3,fun _ => p18_1_1_3_2⟩
theorem w1 : Aus 7 20 2 5 1 :=
  D1 (d := 18) (by decide) (by decide) (by decide)
    ⟨fun _ => p18_1_1_3_2,fun _ => p18_0_2_4_1⟩
    ⟨fun _ => V28.small16_2,fun _ => V28.small16_1⟩
theorem w2 : Aus 7 20 2 5 2 :=
  D0 (d := 18) (by decide) (by decide) (by decide) (by decide)
    ⟨fun _ => p18_2_0_2_3,fun _ => p18_1_1_3_2⟩
end Kern.ZN.Z10.Kind
