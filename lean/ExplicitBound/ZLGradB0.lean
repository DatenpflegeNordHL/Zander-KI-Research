/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLFolgen
import ExplicitBound.ZLGrossgrad

open Finset
namespace ZL.Zahl
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {U W : Finset (Fin d)} {x : Fin d} {a : Fin k}

theorem block0 : ∀ t, 7066 < t → t ≤ 16882 → Grossgrad klein 19105 3 t := by
  intro t lo hi
  by_cases q0 : t ≤ 15495
  · exact ⟨7067, 15495, 439, (74255073941/500000000000), (44897651861/125000000000), by omega, by omega,
      by decide, ⟨t77, 985754/10000, by decide +kernel⟩,
      ⟨t21, 565105/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 16845
  · exact ⟨15496, 16845, 241, (47710797429/500000000000), (285998180557/1000000000000), by omega, by omega,
      by decide, ⟨t28, 1320340/10000, by decide +kernel⟩,
      ⟨t45, 928766/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨16846, 16882, 191, (18152713231/200000000000), (267030747519/1000000000000), by omega, by omega,
      by decide, ⟨t51, 1451120/10000, by decide +kernel⟩,
      ⟨t114, 1124032/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block1 : ∀ t, 43669 < t → t ≤ 75999 → Grossgrad klein 100450 19105 t := by
  intro t lo hi
  by_cases q0 : t ≤ 74169
  · exact ⟨43670, 74169, 954, (13569937631/250000000000), (29871431829/250000000000), by omega, by omega,
      by decide, ⟨t49, 2336396/10000, by decide +kernel⟩,
      ⟨t136, 1883663/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 75993
  · exact ⟨74170, 75993, 649, (20438706059/500000000000), (2862313567/31250000000), by omega, by omega,
      by decide, ⟨t24, 2888619/10000, by decide +kernel⟩,
      ⟨t20, 1869012/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨75994, 75999, 626, (10078275853/250000000000), (44243168523/500000000000), by omega, by omega,
      by decide, ⟨t47, 3082085/10000, by decide +kernel⟩,
      ⟨t20, 1937025/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block2 : ∀ t, 28755 < t → t ≤ 75999 → Grossgrad klein 187682 100450 t := by
  intro t lo hi
  by_cases q0 : t ≤ 69217
  · exact ⟨28756, 69217, 1595, (16988163623/250000000000), (1747016237/15625000000), by omega, by omega,
      by decide, ⟨t50, 1895916/10000, by decide +kernel⟩,
      ⟨t85, 1406049/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 75629
  · exact ⟨69218, 75629, 1377, (21183299313/500000000000), (14943430383/200000000000), by omega, by omega,
      by decide, ⟨t24, 2790524/10000, by decide +kernel⟩,
      ⟨t133, 2371489/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨75630, 75999, 1339, (40442352947/1000000000000), (8996962539/125000000000), by omega, by omega,
      by decide, ⟨t47, 3072468/10000, by decide +kernel⟩,
      ⟨t133, 2458845/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block3 : ∀ t, 15290 < t → t ≤ 75999 → Grossgrad klein 280900 187682 t := by
  intro t lo hi
  by_cases q0 : t ≤ 55042
  · exact ⟨15291, 55042, 2062, (24026561509/250000000000), (1445565057/10000000000), by omega, by omega,
      by decide, ⟨t28, 1311578/10000, by decide +kernel⟩,
      ⟨t128, 1114627/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 73304
  · exact ⟨55043, 73304, 1901, (47854141907/1000000000000), (78734512303/1000000000000), by omega, by omega,
      by decide, ⟨t48, 2623046/10000, by decide +kernel⟩,
      ⟨t131, 2114768/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q2 : t ≤ 75780
  · exact ⟨73305, 75780, 1823, (10281591843/250000000000), (69600141439/1000000000000), by omega, by omega,
      by decide, ⟨t24, 2871726/10000, by decide +kernel⟩,
      ⟨t155, 2532624/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨75781, 75999, 1812, (1009292049/25000000000), (68423834209/1000000000000), by omega, by omega,
      by decide, ⟨t47, 3077762/10000, by decide +kernel⟩,
      ⟨t155, 2575041/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

end ZL.Zahl
