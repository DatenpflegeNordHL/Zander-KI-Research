/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLVor
import ExplicitBound.ZLGrossgrad

open Finset
namespace ZL.Zahl
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {U W : Finset (Fin d)} {x : Fin d} {a : Fin k}

theorem grenzeGross (m : Minimal B c P L) (g : Gebiet gross c L U)
    (dach : Dach 2 119999 c U) (ex : Ausschluss c U 22 0)
    (red : Kontakt c U x a W) : W.card < 16278678 := by
  have z0 := start_eins c a W
  have z1 := z0.schritt (n := 184659) (haupt m g red (standard dach 1)
    (D := 119999) (l := 1824) (ρ := (349708077377/1000000000000)) (by decide) (by decide)
    ⟨t58, 449974/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z2 := z1.schritt (n := 418529) (haupt m g red (standard dach 184659)
    (D := 119999) (l := 2745) (ρ := (271819735657/1000000000000)) (by decide) (by decide)
    ⟨t57, 552212/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z3 := z2.schritt (n := 701495) (haupt m g red (standard dach 418529)
    (D := 119999) (l := 3554) (ρ := (362749813/1562500000)) (by decide) (by decide)
    ⟨t56, 628302/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z4 := z3.schritt (n := 1035420) (haupt m g red (standard dach 701495)
    (D := 119999) (l := 4318) (ρ := (41305702339/200000000000)) (by decide) (by decide)
    ⟨t102, 758617/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z5 := z4.schritt (n := 1424044) (haupt m g red (standard dach 1035420)
    (D := 119999) (l := 5063) (ρ := (94278926957/500000000000)) (by decide) (by decide)
    ⟨t55, 750019/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z6 := z5.schritt (n := 1869289) (haupt m g red (standard dach 1424044)
    (D := 119999) (l := 5801) (ρ := (86967581013/500000000000)) (by decide) (by decide)
    ⟨t78, 841972/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z7 := z6.schritt (n := 2376413) (haupt m g red (standard dach 1869289)
    (D := 119999) (l := 6541) (ρ := (162856209389/1000000000000)) (by decide) (by decide)
    ⟨t101, 933779/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z8 := z7.schritt (n := 2947145) (haupt m g red (standard dach 2376413)
    (D := 119999) (l := 7284) (ρ := (15290068219/100000000000)) (by decide) (by decide)
    ⟨t54, 899561/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z9 := z8.schritt (n := 3585305) (haupt m g red (standard dach 2947145)
    (D := 119999) (l := 8034) (ρ := (72246062753/500000000000)) (by decide) (by decide)
    ⟨t77, 990851/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z10 := z9.schritt (n := 4296576) (haupt m g red (standard dach 3585305)
    (D := 119999) (l := 8795) (ρ := (137588594571/1000000000000)) (by decide) (by decide)
    ⟨t77, 1036703/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z11 := z10.schritt (n := 5081925) (haupt m g red (standard dach 4296576)
    (D := 119999) (l := 9565) (ρ := (130902367287/1000000000000)) (by decide) (by decide)
    ⟨t53, 1030829/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z12 := z11.schritt (n := 5947260) (haupt m g red (standard dach 5081925)
    (D := 119999) (l := 10347) (ρ := (62652564849/500000000000)) (by decide) (by decide)
    ⟨t76, 1124508/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z13 := z12.schritt (n := 6898017) (haupt m g red (standard dach 5947260)
    (D := 119999) (l := 11143) (ρ := (6020892827/50000000000)) (by decide) (by decide)
    ⟨t76, 1167004/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z14 := z13.schritt (n := 7938485) (haupt m g red (standard dach 6898017)
    (D := 119999) (l := 11954) (ρ := (28983979183/250000000000)) (by decide) (by decide)
    ⟨t29, 1093322/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z15 := z14.schritt (n := 9073541) (haupt m g red (standard dach 7938485)
    (D := 119999) (l := 12780) (ρ := (55928670073/500000000000)) (by decide) (by decide)
    ⟨t29, 1130470/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z16 := z15.schritt (n := 10299164) (haupt m g red (standard dach 9073541)
    (D := 119999) (l := 13616) (ρ := (13417473303/125000000000)) (by decide) (by decide)
    ⟨t52, 1229960/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z17 := z16.schritt (n := 11627710) (haupt m g red (standard dach 10299164)
    (D := 119999) (l := 14468) (ρ := (103926975737/1000000000000)) (by decide) (by decide)
    ⟨t52, 1267820/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z18 := z17.schritt (n := 13063436) (haupt m g red (standard dach 11627710)
    (D := 119999) (l := 15335) (ρ := (100709486553/1000000000000)) (by decide) (by decide)
    ⟨t75, 1368983/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z19 := z18.schritt (n := 14612024) (haupt m g red (standard dach 13063436)
    (D := 119999) (l := 16218) (ρ := (24440037289/250000000000)) (by decide) (by decide)
    ⟨t75, 1407887/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  have z20 := z19.schritt (n := 16278678) (haupt m g red (standard dach 14612024)
    (D := 119999) (l := 17118) (ρ := (95004031813/1000000000000)) (by decide) (by decide)
    ⟨t75, 1446419/10000, by decide +kernel⟩ (by decide +kernel) (by intros; omega))
  exact z20.grenze red ex

end ZL.Zahl
