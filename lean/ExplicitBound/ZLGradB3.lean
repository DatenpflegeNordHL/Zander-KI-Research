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

theorem block12 : ∀ t, 12119 < t → t ≤ 75999 → Grossgrad klein 2220549 1865337 t := by
  intro t lo hi
  by_cases q0 : t ≤ 13342
  · exact ⟨12120, 13342, 5945, (13637603317/125000000000), (76454056617/500000000000), by omega, by omega,
      by decide, ⟨t52, 1230853/10000, by decide +kernel⟩,
      ⟨t53, 870344/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 31275
  · exact ⟨13343, 31275, 5943, (25894904111/250000000000), (908038339/6250000000), by omega, by omega,
      by decide, ⟨t52, 1291462/10000, by decide +kernel⟩,
      ⟨t53, 913201/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨31276, 75999, 5919, (65011032253/1000000000000), (93600470853/1000000000000), by omega, by omega,
      by decide, ⟨t50, 1977245/10000, by decide +kernel⟩,
      ⟨t54, 1398123/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block13 : ∀ t, 13207 < t → t ≤ 75999 → Grossgrad klein 2619269 2220549 t := by
  intro t lo hi
  by_cases q0 : t ≤ 15045
  · exact ⟨13208, 15045, 6458, (52074677647/500000000000), (29102899797/200000000000), by omega, by omega,
      by decide, ⟨t52, 1284912/10000, by decide +kernel⟩,
      ⟨t29, 861945/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 41919
  · exact ⟨15046, 41919, 6456, (96943689469/1000000000000), (543186971/4000000000), by omega, by omega,
      by decide, ⟨t28, 1301028/10000, by decide +kernel⟩,
      ⟨t29, 919966/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨41920, 75999, 6422, (55452358003/1000000000000), (40404435677/500000000000), by omega, by omega,
      by decide, ⟨t49, 2289104/10000, by decide +kernel⟩,
      ⟨t78, 1697645/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block14 : ∀ t, 14191 < t → t ≤ 75999 → Grossgrad klein 3065047 2619269 t := by
  intro t lo hi
  by_cases q0 : t ≤ 16079
  · exact ⟨14192, 16079, 6987, (50096915993/500000000000), (27855298879/200000000000), by omega, by omega,
      by decide, ⟨t52, 1331915/10000, by decide +kernel⟩,
      ⟨t52, 941806/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 43042
  · exact ⟨16080, 43042, 6985, (93546552639/1000000000000), (130940076439/1000000000000), by omega, by omega,
      by decide, ⟨t28, 1344990/10000, by decide +kernel⟩,
      ⟨t52, 998063/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨43043, 75999, 6954, (54691408959/1000000000000), (79295885571/1000000000000), by omega, by omega,
      by decide, ⟨t49, 2319563/10000, by decide +kernel⟩,
      ⟨t54, 1640179/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block15 : ∀ t, 15276 < t → t ≤ 75999 → Grossgrad klein 3562548 3065047 t := by
  intro t lo hi
  by_cases q0 : t ≤ 17249
  · exact ⟨15277, 17249, 7534, (96153562607/1000000000000), (133946331571/1000000000000), by omega, by omega,
      by decide, ⟨t28, 1310977/10000, by decide +kernel⟩,
      ⟨t52, 977145/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 48456
  · exact ⟨17250, 48456, 7532, (89620033623/1000000000000), (25124097353/200000000000), by omega, by omega,
      by decide, ⟨t51, 1468417/10000, by decide +kernel⟩,
      ⟨t52, 1038327/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨48457, 75999, 7499, (51299232641/1000000000000), (74358626403/1000000000000), by omega, by omega,
      by decide, ⟨t25, 2334826/10000, by decide +kernel⟩,
      ⟨t77, 1825217/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

end ZL.Zahl
