/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLVor
import ExplicitBound.ZLGrossgrad
import ExplicitBound.ZLGradB0
import ExplicitBound.ZLGradB1
import ExplicitBound.ZLGradB2
import ExplicitBound.ZLGradB3
import ExplicitBound.ZLGradB4

open Finset
namespace ZL.Zahl
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {U W : Finset (Fin d)} {x : Fin d} {a : Fin k}

theorem grenzeKlein (m : Minimal B c P L) (g : Gebiet klein c L U)
    (dach : Dach 2 75999 c U) (ex : Ausschluss c U 18 3)
    (red : Kontakt c U x a W) : W.card < 4112550 := by
  have z0 := start_drei c a W
  have z1 := z0.schritt (n := 19105) (haupt m g red (vor m g ex)
    (D := 7066) (l := 553) (ρ := (157492386693/250000000000)) (by decide) (by decide)
    ⟨t107, 287949/10000, by decide +kernel⟩ (by decide +kernel) block0)
  have z2 := z1.schritt (n := 100450) (haupt m g red (standard dach 19105)
    (D := 43669) (l := 1268) (ρ := (375067387439/1000000000000)) (by decide) (by decide)
    ⟨t128, 453839/10000, by decide +kernel⟩ (by decide +kernel) block1)
  have z3 := z2.schritt (n := 187682) (haupt m g red (standard dach 100450)
    (D := 28755) (l := 1733) (ρ := (311571628069/1000000000000)) (by decide) (by decide)
    ⟨t81, 487345/10000, by decide +kernel⟩ (by decide +kernel) block2)
  have z4 := z3.schritt (n := 280900) (haupt m g red (standard dach 187682)
    (D := 15290) (l := 2120) (ρ := (138710840417/500000000000)) (by decide) (by decide)
    ⟨t127, 586941/10000, by decide +kernel⟩ (by decide +kernel) block3)
  have z5 := z4.schritt (n := 383249) (haupt m g red (standard dach 280900)
    (D := 5099) (l := 2477) (ρ := (253749950767/1000000000000)) (by decide) (by decide)
    ⟨t80, 580211/10000, by decide +kernel⟩ (by decide +kernel) block4)
  have z6 := z5.schritt (n := 507635) (haupt m g red (standard dach 383249)
    (D := 5853) (l := 2850) (ρ := (233499346177/1000000000000)) (by decide) (by decide)
    ⟨t103, 653821/10000, by decide +kernel⟩ (by decide +kernel) block5)
  have z7 := z6.schritt (n := 656817) (haupt m g red (standard dach 507635)
    (D := 6680) (l := 3242) (ρ := (108478522269/500000000000)) (by decide) (by decide)
    ⟨t56, 636547/10000, by decide +kernel⟩ (by decide +kernel) block6)
  have z8 := z7.schritt (n := 832961) (haupt m g red (standard dach 656817)
    (D := 7513) (l := 3651) (ρ := (202446688533/1000000000000)) (by decide) (by decide)
    ⟨t79, 708463/10000, by decide +kernel⟩ (by decide +kernel) block7)
  have z9 := z8.schritt (n := 1039635) (haupt m g red (standard dach 832961)
    (D := 8312) (l := 4079) (ρ := (38159882427/200000000000)) (by decide) (by decide)
    ⟨t102, 782112/10000, by decide +kernel⟩ (by decide +kernel) block8)
  have z10 := z9.schritt (n := 1278549) (haupt m g red (standard dach 1039635)
    (D := 9229) (l := 4523) (ρ := (89822484557/500000000000)) (by decide) (by decide)
    ⟨t55, 751900/10000, by decide +kernel⟩ (by decide +kernel) block9)
  have z11 := z10.schritt (n := 1552407) (haupt m g red (standard dach 1278549)
    (D := 10207) (l := 4984) (ρ := (169833187069/1000000000000)) (by decide) (by decide)
    ⟨t78, 827799/10000, by decide +kernel⟩ (by decide +kernel) block10)
  have z12 := z11.schritt (n := 1865337) (haupt m g red (standard dach 1552407)
    (D := 11135) (l := 5464) (ρ := (20223873249/125000000000)) (by decide) (by decide)
    ⟨t78, 866631/10000, by decide +kernel⟩ (by decide +kernel) block11)
  have z13 := z12.schritt (n := 2220549) (haupt m g red (standard dach 1865337)
    (D := 12119) (l := 5961) (ρ := (77253992693/500000000000)) (by decide) (by decide)
    ⟨t78, 905277/10000, by decide +kernel⟩ (by decide +kernel) block12)
  have z14 := z13.schritt (n := 2619269) (haupt m g red (standard dach 2220549)
    (D := 13207) (l := 6474) (ρ := (11498697/78125000)) (by decide) (by decide)
    ⟨t54, 899536/10000, by decide +kernel⟩ (by decide +kernel) block13)
  have z15 := z14.schritt (n := 3065047) (haupt m g red (standard dach 2619269)
    (D := 14191) (l := 7003) (ρ := (140808941607/1000000000000)) (by decide) (by decide)
    ⟨t77, 981268/10000, by decide +kernel⟩ (by decide +kernel) block14)
  have z16 := z15.schritt (n := 3562548) (haupt m g red (standard dach 3065047)
    (D := 15276) (l := 7550) (ρ := (8459960293/62500000000)) (by decide) (by decide)
    ⟨t77, 1018868/10000, by decide +kernel⟩ (by decide +kernel) block15)
  have z17 := z16.schritt (n := 4112550) (haupt m g red (standard dach 3562548)
    (D := 16541) (l := 8112) (ρ := (4053598441/31250000000)) (by decide) (by decide)
    ⟨t53, 1006947/10000, by decide +kernel⟩ (by decide +kernel) block16)
  exact z17.grenze red ex

end ZL.Zahl
