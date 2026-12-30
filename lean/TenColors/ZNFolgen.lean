/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNQ
import TenColors.Qeins

namespace Kern.ZN

theorem basis (r : ℕ) (a : 4 ≤ r) (b : r < 7) : ∀ s, Aus (r+2) (4*r+2) 3 3 s := by
  rcases (by omega : r = 4 ∨ r = 5 ∨ r = 6) with rfl | rfl | rfl
  · exact q_sechs
  · exact q_sieben
  · exact q_acht

theorem q_neun (two : LokalZwei) (null : Aus 9 30 3 3 0) (one : Aus 9 30 3 3 1)
    (s : ℕ) : Aus 9 30 3 3 s := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 3 < s) with
    rfl | rfl | rfl | rfl | large
  · exact null
  · exact one
  · exact q_zwei (q := 7) two le_rfl basis
  · exact q_drei (q := 7) (by omega) (voll_vor_Q basis 6 (by omega))
  · exact .leer (by omega)

theorem neun (q9 : ∀ s, Aus 9 30 3 3 s) :
    IsLeast (dimensionen 9 5) 36 ∧ IsLeast (dimensionen 9 6) 36 := by
  have v : Voll 9 36 := by
    refine voll_vor_Q (q := 8) ?_ 9 (by omega)
    intro r a b
    rcases (by omega : r < 7 ∨ r = 7) with small | rfl
    · exact basis r a small
    · exact q9
  exact ⟨kleinste (m := 9) v.raute (by omega) (by omega),
    kleinste (m := 9) v.raute (by omega) (by omega)⟩

theorem q_zehn (q9 : ∀ s, Aus 9 30 3 3 s)
    (z : ∀ s, Aus 10 32 4 3 s) (s : ℕ) : Aus 10 34 3 3 s := by
  obtain ⟨b8, a8, a7⟩ := dreisatz (q := 6) (by omega) (fun r a b => basis r a (by omega))
  exact Aus.drei_oben (p := 7) (m := 25) (lokalB_ab (by omega))
    (fun i => (z i).dual) q9 b8 a8 a7 s

theorem zehn (q9 : ∀ s, Aus 9 30 3 3 s) (z : ∀ s, Aus 10 32 4 3 s) :
    IsLeast (dimensionen 10 5) 40 ∧ IsLeast (dimensionen 10 6) 40 := by
  have v : Voll 10 40 := by
    refine voll_vor_Q (q := 9) ?_ 10 (by omega)
    intro r a b
    rcases (by omega : r < 7 ∨ r = 7 ∨ r = 8) with small | rfl | rfl
    · exact basis r a small
    · exact q9
    · exact q_zehn q9 z
  exact ⟨kleinste (m := 10) v.raute (by omega) (by omega),
    kleinste (m := 10) v.raute (by omega) (by omega)⟩

theorem formel_qfaelle
    (hQ : ∀ q, 7 ≤ q → ∀ s, s ≤ 2 → Aus (q+2) (4*q+2) 3 3 s) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  refine formel_drei ?_ k
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro four s
    rcases (by omega : q = 4 ∨ q = 5 ∨ q = 6 ∨ 7 ≤ q) with rfl | rfl | rfl | big
    · exact q_sechs s
    · exact q_sieben s
    · exact q_acht s
    rcases (by omega : s ≤ 2 ∨ s = 3 ∨ 3 < s) with small | rfl | large
    · exact hQ q big s small
    · exact q_drei four (voll_vor_Q (q := q) (fun r hr lt => ih r lt hr) (q-1) (by omega))
    · exact .leer (by omega)
theorem formel_qrest (zwei : LokalZwei) (ten : LokalZehn) (low : LokalD77)
    (null : ∀ j, 9 ≤ j → Aus j (4*j-6) 3 3 0)
    (eins : ∀ j, 9 ≤ j → j ≤ 21 → Aus j (4*j-6) 3 3 1) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  refine formel_drei ?_ k
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro four s
    rcases (by omega : q = 4 ∨ q = 5 ∨ q = 6 ∨ 7 ≤ q) with rfl | rfl | rfl | big
    · exact q_sechs s
    · exact q_sieben s
    · exact q_acht s
    have prev (i) (hi : 4 ≤ i) (lt : i < q) := ih i lt hi
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 3 < s) with
      rfl | rfl | rfl | rfl | large
    · rw [show 4*q+2 = 4*(q+2)-6 by omega]
      exact null _ (by omega)
    · by_cases b : 20 ≤ q
      · exact q_eins ten low b prev
      rw [show 4*q+2 = 4*(q+2)-6 by omega]
      exact eins _ (by omega) (by omega)
    · exact q_zwei zwei big prev
    · exact q_drei four (voll_vor_Q prev (q-1) (by omega))
    · exact .leer (by omega)

/-- The version with the small SAT instances in place of the twenty-point exclusion. -/
theorem formel_qsat (sat : ZertifikateZwei) (ten : LokalZehn) (low : LokalD77)
    (null : ∀ j, 9 ≤ j → Aus j (4*j-6) 3 3 0)
    (eins : ∀ j, 9 ≤ j → j ≤ 21 → Aus j (4*j-6) 3 3 1) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel_qrest (lokalZwei_von sat) ten low null eins k

end Kern.ZN
