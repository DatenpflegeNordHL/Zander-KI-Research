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

theorem block8 : ∀ t, 8312 < t → t ≤ 75999 → Grossgrad klein 1039635 832961 t := by
  intro t lo hi
  by_cases q0 : t ≤ 9817
  · exact ⟨8313, 9817, 4063, (67642263639/500000000000), (46985499511/250000000000), by omega, by omega,
      by decide, ⟨t53, 1019374/10000, by decide +kernel⟩,
      ⟨t77, 755988/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 26979
  · exact ⟨9818, 26979, 4060, (123511655691/1000000000000), (17252838511/100000000000), by omega, by omega,
      by decide, ⟨t53, 1107813/10000, by decide +kernel⟩,
      ⟨t54, 783342/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨26980, 75999, 4026, (70277815477/1000000000000), (20611956457/200000000000), by omega, by omega,
      by decide, ⟨t50, 1836436/10000, by decide +kernel⟩,
      ⟨t56, 1298556/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block9 : ∀ t, 9229 < t → t ≤ 75999 → Grossgrad klein 1278549 1039635 t := by
  intro t lo hi
  by_cases q0 : t ≤ 10199
  · exact ⟨9230, 10199, 4507, (798423897/6250000000), (35512752927/200000000000), by omega, by omega,
      by decide, ⟨t53, 1074127/10000, by decide +kernel⟩,
      ⟨t53, 756585/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 22702
  · exact ⟨10200, 22702, 4505, (24193777081/200000000000), (16840829677/100000000000), by omega, by omega,
      by decide, ⟨t53, 1129158/10000, by decide +kernel⟩,
      ⟨t77, 837406/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨22703, 75999, 4483, (77001281169/1000000000000), (111572054633/1000000000000), by omega, by omega,
      by decide, ⟨t50, 1684599/10000, by decide +kernel⟩,
      ⟨t55, 1191191/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block10 : ∀ t, 10207 < t → t ≤ 75999 → Grossgrad klein 1552407 1278549 t := by
  intro t lo hi
  by_cases q0 : t ≤ 11831
  · exact ⟨10208, 11831, 4968, (120917216827/1000000000000), (167587591857/1000000000000), by omega, by omega,
      by decide, ⟨t53, 1129601/10000, by decide +kernel⟩,
      ⟨t53, 798749/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 32821
  · exact ⟨11832, 32821, 4965, (6908151913/62500000000), (30975991653/200000000000), by omega, by omega,
      by decide, ⟨t52, 1216141/10000, by decide +kernel⟩,
      ⟨t53, 859941/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨32822, 75999, 4931, (1576009689/25000000000), (11587763327/125000000000), by omega, by omega,
      by decide, ⟨t49, 2025524/10000, by decide +kernel⟩,
      ⟨t79, 1502169/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block11 : ∀ t, 11135 < t → t ≤ 75999 → Grossgrad klein 1865337 1552407 t := by
  intro t lo hi
  by_cases q0 : t ≤ 12429
  · exact ⟨11136, 12429, 5447, (28716936351/250000000000), (159970446791/1000000000000), by omega, by omega,
      by decide, ⟨t29, 1119285/10000, by decide +kernel⟩,
      ⟨t53, 834266/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 30470
  · exact ⟨12430, 30470, 5445, (53810320181/500000000000), (15086569301/100000000000), by omega, by omega,
      by decide, ⟨t52, 1246495/10000, by decide +kernel⟩,
      ⟨t53, 881405/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨30471, 75999, 5419, (65909620657/1000000000000), (95366020131/1000000000000), by omega, by omega,
      by decide, ⟨t50, 1951633/10000, by decide +kernel⟩,
      ⟨t78, 1447370/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

end ZL.Zahl
