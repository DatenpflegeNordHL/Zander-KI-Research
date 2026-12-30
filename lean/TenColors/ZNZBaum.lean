/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG26Rand
import TenColors.ZNMehr
import TenColors.ZNZ16
import TenColors.ZNZ20
import TenColors.ZNZ28

namespace Kern.ZN
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem zehn_baum
    (g26 : Stufe 8 22 3 4 1 → Stufe 7 20 2 4 1 → Innen 9 26 4 1)
    (z12_8_9_8 : Aus 10 12 8 9 8)
    (z14_8_8_7 : Aus 10 14 8 8 7)
    (testz18_7_7_5 : Innen 10 18 7 5)
    (z20_6_7_4 : Aus 10 20 6 7 4)
    (testz22_6_6_3 : Innen 10 22 6 3)
    (testz22_6_6_4 : Innen 10 22 6 4)
    (testz26_5_5_2 : Innen 10 26 5 2)
    (z28_4_5_1 : Aus 10 28 4 5 1)
    (testz30_4_4_0 : Innen 10 30 4 0)
    (testz30_4_4_1 : Innen 10 30 4 1)
    : (∀ s, Aus 10 32 4 3 s) ∧ (∀ s, Aus 10 34 3 3 s) ∧
      IsLeast (dimensionen 10 5) 40 ∧ IsLeast (dimensionen 10 6) 40 := by
  have p12_0_1_2_6 : Aus 9 12 7 8 6 :=
    zwoelfA
  have p12_1_0_1_7 : Aus 9 12 7 8 7 :=
    zwoelfB
  have p14_1_1_1_6 : Aus 9 14 7 7 6 :=
    innen (d := 12)
      ⟨fun _ => p12_1_0_1_7.dual, fun _ => p12_0_1_2_6.dual⟩
      G14.result
  have p16_1_1_2_5 : Aus 9 16 6 7 5 :=
    g16 p14_1_1_1_6
  have p16_2_0_1_6 : Aus 9 16 6 7 6 :=
    D0 (d := 14) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => p14_2_0_0_7, fun _ => p14_1_1_1_6⟩
  have p18_1_1_3_2 : Aus 7 18 3 5 2 :=
    D1 (d := 16) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad (pad p16_1_1_2_5)), fun _ => p16_0_2_3_2⟩
      ⟨fun _ => p14_1_0_2_3, fun _ => p14_0_1_3_2⟩
  have p18_1_2_2_4 : Aus 9 18 6 6 4 :=
    innen (d := 16)
      ⟨fun _ => p16_1_1_2_5.dual, fun _ => p16_0_2_3_4.dual⟩
      (R18.result ⟨fun _ => pad p14_1_1_1_6,fun _ => pad k14⟩)
  have p18_2_0_2_3 : Aus 7 18 3 5 3 :=
    D0 (d := 16) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad (pad p16_2_0_1_6)), fun _ => (pad (pad p16_1_1_2_5))⟩
  have p18_2_1_1_5 : Aus 9 18 6 6 5 :=
    D1 (d := 16) (by decide) (by decide) (by decide)
      ⟨fun _ => p16_2_0_1_6.dual, fun _ => p16_1_1_2_5.dual⟩
      ⟨fun _ => p14_2_0_0_6, fun _ => (pad p14_1_1_1_6)⟩
  have p18_3_0_0_6 : Aus 9 18 6 6 6 :=
    D0 (d := 16) (by decide) (by decide) (by decide) (by decide)
      ⟨fun h => by omega, fun _ => p16_2_0_1_6.dual⟩
  have p20_1_2_3_3 : Aus 9 20 5 6 3 :=
    D2 (d := 18) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p18_1_2_2_4, fun _ => p18_0_3_3_3⟩
      ⟨fun _ => (pad p16_1_1_2_5), fun _ => p16_0_2_3_3⟩
      ⟨fun _ => p14_1_0_2_4, fun _ => p14_0_1_3_3⟩
  have p20_2_1_2_4 : Aus 9 20 5 6 4 :=
    D1 (d := 18) (by decide) (by decide) (by decide)
      ⟨fun _ => p18_2_1_1_5, fun _ => p18_1_2_2_4⟩
      ⟨fun _ => (pad p16_2_0_1_6), fun _ => (pad p16_1_1_2_5)⟩
  have p20_3_0_1_5 : Aus 9 20 5 6 5 :=
    D0 (d := 18) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => p18_3_0_0_6, fun _ => p18_2_1_1_5⟩
  have p22_1_3_3_2 : Aus 9 22 5 5 2 :=
    innen (d := 20)
      ⟨fun _ => p20_1_2_3_3.dual, fun _ => p20_0_3_4_2.dual⟩
      (R22.result
        ⟨fun _ => (pad p18_1_2_2_4), fun _ => p18_0_3_3_2⟩
        ⟨fun _ => (pad (pad p16_1_1_2_5)), fun _ => p16_0_2_3_2⟩)
  have p22_2_2_2_3 : Aus 9 22 5 5 3 :=
    D2 (d := 20) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p20_2_1_2_4.dual, fun _ => p20_1_2_3_3.dual⟩
      ⟨fun _ => (pad p18_2_1_1_5), fun _ => (pad p18_1_2_2_4)⟩
      ⟨fun _ => (pad (pad p16_2_0_1_6)), fun _ => (pad (pad p16_1_1_2_5))⟩
  have p22_3_1_1_4 : Aus 9 22 5 5 4 :=
    D1 (d := 20) (by decide) (by decide) (by decide)
      ⟨fun _ => p20_3_0_1_5.dual, fun _ => p20_2_1_2_4.dual⟩
      ⟨fun _ => (pad p18_3_0_0_6), fun _ => (pad p18_2_1_1_5)⟩
  have p22_4_0_0_5 : Aus 9 22 5 5 5 :=
    D0 (d := 20) (by decide) (by decide) (by decide) (by decide)
      ⟨fun h => by omega, fun _ => p20_3_0_1_5.dual⟩
  have p24_1_3_4_1 : Aus 9 24 4 5 1 :=
    k24
  have p24_2_2_3_2 : Aus 9 24 4 5 2 :=
    D2 (d := 22) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p22_2_2_2_3, fun _ => p22_1_3_3_2⟩
      ⟨fun _ => (pad p20_2_1_2_4), fun _ => (pad p20_1_2_3_3)⟩
      ⟨fun _ => p18_2_0_2_3, fun _ => p18_1_1_3_2⟩
  have p24_3_1_2_3 : Aus 9 24 4 5 3 :=
    D1 (d := 22) (by decide) (by decide) (by decide)
      ⟨fun _ => p22_3_1_1_4, fun _ => p22_2_2_2_3⟩
      ⟨fun _ => (pad p20_3_0_1_5), fun _ => (pad p20_2_1_2_4)⟩
  have p24_4_0_1_4 : Aus 9 24 4 5 4 :=
    D0 (d := 22) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => p22_4_0_0_5, fun _ => p22_3_1_1_4⟩
  have p26_2_3_3_1 : Aus 9 26 4 4 1 :=
    innen (d := 24)
      ⟨fun _ => p24_2_2_3_2.dual, fun _ => p24_1_3_4_1.dual⟩
      (g26
        ⟨fun _ => p22_2_2_2_2, fun _ => p22_1_3_3_1⟩
        ⟨fun _ => p20_2_1_2_2, fun _ => p20_1_2_3_1⟩)
  have p26_3_2_2_2 : Aus 9 26 4 4 2 :=
    D2 (d := 24) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p24_3_1_2_3.dual, fun _ => p24_2_2_3_2.dual⟩
      ⟨fun _ => p22_3_1_1_3, fun _ => p22_2_2_2_2⟩
      ⟨fun _ => p20_3_0_1_3, fun _ => p20_2_1_2_2⟩
  have p26_4_1_1_3 : Aus 9 26 4 4 3 :=
    D1 (d := 24) (by decide) (by decide) (by decide)
      ⟨fun _ => p24_4_0_1_4.dual, fun _ => p24_3_1_2_3.dual⟩
      ⟨fun _ => p22_4_0_0_4, fun _ => p22_3_1_1_3⟩
  have p94 (i : ℕ) : Aus 9 26 4 4 i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i) with rfl|rfl|rfl|rfl|rfl|big
    · exact p26_1_4_4_0
    · exact p26_2_3_3_1
    · exact p26_3_2_2_2
    · exact p26_4_1_1_3
    · exact p94_vier p24_4_0_1_4
    · exact .leer (by omega)
  have b := lokalB_vierundzwanzig
  have p83 := paar_drei (r := 3) b le_rfl acht22 sieben20voll sechs18 anker64 anker54
  have p72 := paar_zwei (q := 3) le_rfl sieben20voll sechs18 anker54
  have p93 := paar_drei (r := 4) b (by omega) p94 p83 p72 anker74voll anker64
  have p82 := paar_zwei (q := 4) (by omega) p83 p72 anker64
  have a84 := Anker.vier (q := 4) (by omega) p83 p72 anker74voll anker64
  have z30_4_4_0 : Aus 10 30 4 4 0 :=
    innen (d := 28)
      ⟨fun _ => z28_4_5_1.dual, fun _ => Z28.result.dual⟩
      testz30_4_4_0
  have z22_6_6_3 : Aus 10 22 6 6 3 :=
    innen (d := 20)
      ⟨fun _ => z20_6_7_4.dual, fun _ => Z20.result.dual⟩
      testz22_6_6_3
  have z16_7_8_6 : Aus 10 16 7 8 6 :=
    D1 (d := 14) (by decide) (by decide) (by decide)
      ⟨fun _ => z14_8_8_7, fun _ => k10_14⟩
      ⟨fun _ => p12_1_0_1_7, fun _ => p12_0_1_2_6⟩
  have z18_7_7_5 : Aus 10 18 7 7 5 :=
    innen (d := 16)
      ⟨fun _ => z16_7_8_6.dual, fun _ => Z16.result.dual⟩
      testz18_7_7_5
  have z14_8_8_8 : Aus 10 14 8 8 8 :=
    D0 (d := 12) (by decide) (by decide) (by decide) (by decide)
      ⟨fun e => by omega, fun _ => z12_8_9_8.dual⟩
  have z16_7_8_7 : Aus 10 16 7 8 7 :=
    D0 (d := 14) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => z14_8_8_8, fun _ => z14_8_8_7⟩
  have z18_7_7_6 : Aus 10 18 7 7 6 :=
    D1 (d := 16) (by decide) (by decide) (by decide)
      ⟨fun _ => z16_7_8_7.dual, fun _ => z16_7_8_6.dual⟩
      ⟨fun _ => p14_2_0_0_7, fun _ => p14_1_1_1_6⟩
  have z20_6_7_5 : Aus 10 20 6 7 5 :=
    D1 (d := 18) (by decide) (by decide) (by decide)
      ⟨fun _ => z18_7_7_6, fun _ => z18_7_7_5⟩
      ⟨fun _ => p16_2_0_1_6, fun _ => p16_1_1_2_5⟩
  have z22_6_6_4 : Aus 10 22 6 6 4 :=
    innen (d := 20)
      ⟨fun _ => z20_6_7_5.dual, fun _ => z20_6_7_4.dual⟩
      testz22_6_6_4
  have z18_4_6_3 : Aus 8 18 4 6 3 :=
    D1 (d := 16) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad p16_1_1_2_5), fun _ => p16_0_2_3_3⟩
      ⟨fun _ => p14_1_0_2_4, fun _ => p14_0_1_3_3⟩
  have z18_4_6_4 : Aus 8 18 4 6 4 :=
    D0 (d := 16) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad p16_2_0_1_6), fun _ => (pad p16_1_1_2_5)⟩
  have z24_5_6_3 : Aus 10 24 5 6 3 :=
    D2 (d := 22) (by decide) (by decide) 1 (by decide)
      ⟨fun _ => z22_6_6_4, fun _ => z22_6_6_3⟩
      ⟨fun _ => p20_2_1_2_4, fun _ => p20_1_2_3_3⟩
      ⟨fun _ => z18_4_6_4, fun _ => z18_4_6_3⟩
  have z26_5_5_2 : Aus 10 26 5 5 2 :=
    innen (d := 24)
      ⟨fun _ => z24_5_6_3.dual, fun _ => k10_24.dual⟩
      testz26_5_5_2
  have z18_7_7_7 : Aus 10 18 7 7 7 :=
    D0 (d := 16) (by decide) (by decide) (by decide) (by decide)
      ⟨fun e => by omega, fun _ => z16_7_8_7.dual⟩
  have z20_6_7_6 : Aus 10 20 6 7 6 :=
    D0 (d := 18) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => z18_7_7_7, fun _ => z18_7_7_6⟩
  have z22_6_6_5 : Aus 10 22 6 6 5 :=
    D1 (d := 20) (by decide) (by decide) (by decide)
      ⟨fun _ => z20_6_7_6.dual, fun _ => z20_6_7_5.dual⟩
      ⟨fun _ => p18_3_0_0_6, fun _ => p18_2_1_1_5⟩
  have z24_5_6_4 : Aus 10 24 5 6 4 :=
    D1 (d := 22) (by decide) (by decide) (by decide)
      ⟨fun _ => z22_6_6_5, fun _ => z22_6_6_4⟩
      ⟨fun _ => p20_3_0_1_5, fun _ => p20_2_1_2_4⟩
  have z26_5_5_3 : Aus 10 26 5 5 3 :=
    D2 (d := 24) (by decide) (by decide) 1 (by decide)
      ⟨fun _ => z24_5_6_4.dual, fun _ => z24_5_6_3.dual⟩
      ⟨fun _ => p22_3_1_1_4, fun _ => p22_2_2_2_3⟩
      ⟨fun _ => (pad p20_3_0_1_5), fun _ => (pad p20_2_1_2_4)⟩
  have z22_3_5_2 : Aus 8 22 3 5 2 :=
    D1 (d := 20) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad p20_2_1_2_4), fun _ => (pad p20_1_2_3_3)⟩
      ⟨fun _ => p18_2_0_2_3, fun _ => p18_1_1_3_2⟩
  have z22_3_5_3 : Aus 8 22 3 5 3 :=
    D0 (d := 20) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad p20_3_0_1_5), fun _ => (pad p20_2_1_2_4)⟩
  have z28_4_5_2 : Aus 10 28 4 5 2 :=
    D2 (d := 26) (by decide) (by decide) 1 (by decide)
      ⟨fun _ => z26_5_5_3, fun _ => z26_5_5_2⟩
      ⟨fun _ => p24_3_1_2_3, fun _ => p24_2_2_3_2⟩
      ⟨fun _ => z22_3_5_3, fun _ => z22_3_5_2⟩
  have z30_4_4_1 : Aus 10 30 4 4 1 :=
    innen (d := 28)
      ⟨fun _ => z28_4_5_2.dual, fun _ => z28_4_5_1.dual⟩
      testz30_4_4_1
  have z22_6_6_6 : Aus 10 22 6 6 6 :=
    D0 (d := 20) (by decide) (by decide) (by decide) (by decide)
      ⟨fun e => by omega, fun _ => z20_6_7_6.dual⟩
  have z24_5_6_5 : Aus 10 24 5 6 5 :=
    D0 (d := 22) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => z22_6_6_6, fun _ => z22_6_6_5⟩
  have z26_5_5_4 : Aus 10 26 5 5 4 :=
    D1 (d := 24) (by decide) (by decide) (by decide)
      ⟨fun _ => z24_5_6_5.dual, fun _ => z24_5_6_4.dual⟩
      ⟨fun _ => p22_4_0_0_5, fun _ => p22_3_1_1_4⟩
  have z28_4_5_3 : Aus 10 28 4 5 3 :=
    D1 (d := 26) (by decide) (by decide) (by decide)
      ⟨fun _ => z26_5_5_4, fun _ => z26_5_5_3⟩
      ⟨fun _ => p24_4_0_1_4, fun _ => p24_3_1_2_3⟩
  have z30_4_4_2 : Aus 10 30 4 4 2 :=
    D2 (d := 28) (by decide) (by decide) 1 (by decide)
      ⟨fun _ => z28_4_5_3.dual, fun _ => z28_4_5_2.dual⟩
      ⟨fun _ => p26_4_1_1_3, fun _ => p26_3_2_2_2⟩
      ⟨fun _ => (p83 3).dual, fun _ => (p83 2).dual⟩
  have z26_5_5_5 : Aus 10 26 5 5 5 :=
    D0 (d := 24) (by decide) (by decide) (by decide) (by decide)
      ⟨fun e => by omega, fun _ => z24_5_6_5.dual⟩
  have z28_4_5_4 : Aus 10 28 4 5 4 :=
    D0 (d := 26) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => z26_5_5_5, fun _ => z26_5_5_4⟩
  have z26_4_4_4 : Aus 9 26 4 4 4 :=
    D0 (d := 24) (by decide) (by decide) (by decide) (by decide)
      ⟨fun e => by omega, fun _ => p24_4_0_1_4.dual⟩
  have z30_4_4_3 : Aus 10 30 4 4 3 :=
    D1 (d := 28) (by decide) (by decide) (by decide)
      ⟨fun _ => z28_4_5_4.dual, fun _ => z28_4_5_3.dual⟩
      ⟨fun _ => z26_4_4_4, fun _ => p26_4_1_1_3⟩
  have z30_4_4_4 : Aus 10 30 4 4 4 :=
    D0 (d := 28) (by decide) (by decide) (by decide) (by decide)
      ⟨fun e => by omega, fun _ => z28_4_5_4.dual⟩
  have p104 (i : ℕ) : Aus 10 30 4 4 i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i) with rfl|rfl|rfl|rfl|rfl|big
    · exact z30_4_4_0
    · exact z30_4_4_1
    · exact z30_4_4_2
    · exact z30_4_4_3
    · exact z30_4_4_4
    · exact .leer (by omega)
  have z10 := paar_drei (r := 5) b (by omega) p104 p93 p82 a84 anker74voll
  exact ⟨z10, q_zehn (q9_von_p94 p94) z10, zehn (q9_von_p94 p94) z10⟩

end Kern.ZN
