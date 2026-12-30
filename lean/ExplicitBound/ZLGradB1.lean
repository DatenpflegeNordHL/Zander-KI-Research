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

theorem block4 : ∀ t, 5099 < t → t ≤ 75999 → Grossgrad klein 383249 280900 t := by
  intro t lo hi
  by_cases q0 : t ≤ 5880
  · exact ⟨5100, 5880, 2460, (179551743889/1000000000000), (9988004529/40000000000), by omega, by omega,
      by decide, ⟨t78, 837406/10000, by decide +kernel⟩,
      ⟨t79, 592135/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 13708
  · exact ⟨5881, 13708, 2458, (82911934147/500000000000), (11549695593/50000000000), by omega, by omega,
      by decide, ⟨t78, 899242/10000, by decide +kernel⟩,
      ⟨t79, 635860/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q2 : t ≤ 46708
  · exact ⟨13709, 46708, 2432, (102079576881/1000000000000), (149995058723/1000000000000), by omega, by omega,
      by decide, ⟨t52, 1309055/10000, by decide +kernel⟩,
      ⟨t104, 1013989/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q3 : t ≤ 72720
  · exact ⟨46709, 72720, 2321, (2614607859/50000000000), (20706395313/250000000000), by omega, by omega,
      by decide, ⟨t25, 2292326/10000, by decide +kernel⟩,
      ⟨t83, 1790993/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨72721, 75999, 2230, (825940333/20000000000), (67519144413/1000000000000), by omega, by omega,
      by decide, ⟨t24, 2860264/10000, by decide +kernel⟩,
      ⟨t84, 2235971/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block5 : ∀ t, 5853 < t → t ≤ 75999 → Grossgrad klein 507635 383249 t := by
  intro t lo hi
  by_cases q0 : t ≤ 7139
  · exact ⟨5854, 7139, 2834, (41562227263/250000000000), (229155864893/1000000000000), by omega, by omega,
      by decide, ⟨t78, 897176/10000, by decide +kernel⟩,
      ⟨t78, 634399/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 19645
  · exact ⟨7140, 19645, 2830, (147670558409/1000000000000), (51612505243/250000000000), by omega, by omega,
      by decide, ⟨t77, 990832/10000, by decide +kernel⟩,
      ⟨t55, 668019/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q2 : t ≤ 63621
  · exact ⟨19646, 63621, 2795, (8360919473/100000000000), (124058583037/1000000000000), by omega, by omega,
      by decide, ⟨t51, 1567083/10000, by decide +kernel⟩,
      ⟨t104, 1213857/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨63622, 75999, 2666, (11096671689/250000000000), (35185698971/500000000000), by omega, by omega,
      by decide, ⟨t48, 2820062/10000, by decide +kernel⟩,
      ⟨t106, 2177976/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block6 : ∀ t, 6680 < t → t ≤ 75999 → Grossgrad klein 656817 507635 t := by
  intro t lo hi
  by_cases q0 : t ≤ 8030
  · exact ⟨6681, 8030, 3226, (76595453903/500000000000), (213270819609/1000000000000), by omega, by omega,
      by decide, ⟨t77, 958455/10000, by decide +kernel⟩,
      ⟨t78, 677730/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 22337
  · exact ⟨8031, 22337, 3222, (27574743309/200000000000), (9653640907/50000000000), by omega, by omega,
      by decide, ⟨t53, 1001935/10000, by decide +kernel⟩,
      ⟨t78, 743055/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q2 : t ≤ 75989
  · exact ⟨22338, 75989, 3187, (77666452507/1000000000000), (11513745319/100000000000), by omega, by omega,
      by decide, ⟨t50, 1671002/10000, by decide +kernel⟩,
      ⟨t57, 1181577/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨75990, 75999, 3049, (4031419951/100000000000), (63939342747/1000000000000), by omega, by omega,
      by decide, ⟨t47, 3082004/10000, by decide +kernel⟩,
      ⟨t129, 2484791/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem block7 : ∀ t, 7513 < t → t ≤ 75999 → Grossgrad klein 832961 656817 t := by
  intro t lo hi
  by_cases q0 : t ≤ 8920
  · exact ⟨7514, 8920, 3635, (35893551131/250000000000), (199247619947/1000000000000), by omega, by omega,
      by decide, ⟨t77, 1016452/10000, by decide +kernel⟩,
      ⟨t54, 685291/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 23965
  · exact ⟨8921, 23965, 3632, (6507488631/50000000000), (182459055793/1000000000000), by omega, by omega,
      by decide, ⟨t53, 1055994/10000, by decide +kernel⟩,
      ⟨t78, 783146/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨23966, 75999, 3598, (14964502617/200000000000), (110484009709/1000000000000), by omega, by omega,
      by decide, ⟨t50, 1730823/10000, by decide +kernel⟩,
      ⟨t80, 1283613/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

end ZL.Zahl
