/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRang

open Finset
open scoped BigOperators
namespace ZL
def abzugRang (i : ℕ) := if i ≤ 8 then 1000 else 5000 / (i-3) + 1 - 50
def anteilRang (i : ℕ) : ℚ := 1 - (abzugRang i : ℚ) / 1000

theorem anteil_frueh {i : ℕ} (hi : i ≤ 8) : anteilRang i = 0 := by
  norm_num [anteilRang, abzugRang, hi]

theorem anteil_null (i : ℕ) : 0 ≤ anteilRang i := by
  by_cases h : i ≤ 8
  · rw [anteil_frueh h]
  have p := Nat.div_le_div_left (show 5 ≤ i-3 by omega) (by decide : 0 < 5) (a := 5000)
  have e : abzugRang i ≤ 1000 := by unfold abzugRang; split <;> omega
  unfold anteilRang
  linarith only [show (abzugRang i:ℚ) ≤ 1000 by exact_mod_cast e]

theorem anteil_eins (i : ℕ) : anteilRang i ≤ 1 :=
  sub_le_self _ (by positivity)

theorem anteil_spaet {q : ℕ} (h : 9 ≤ q) :
    anteilRang q + 5/((q:ℚ)-3) ≤ 21/20 := by
  have pos : 0 < q - 3 := by omega
  have u : 5000 ≤ (abzugRang q + 50) * (q - 3) := by
    have := Nat.mod_add_div 5000 (q-3)
    have := Nat.mod_lt 5000 pos
    calc
      _ ≤ (q-3) * (5000 / (q-3) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ _ := by rw [Nat.mul_comm]; apply Nat.mul_le_mul_right; unfold abzugRang; split <;> omega
  have hu : (5000:ℚ) ≤ (abzugRang q + (50:ℚ)) * ((q:ℚ) - 3) := by
    have e := (show (5000:ℚ) ≤ ((abzugRang q + 50:ℕ):ℚ) * ((q - 3:ℕ):ℚ) by exact_mod_cast u)
    push_cast [Nat.cast_sub (by omega : 3 ≤ q)] at e
    exact e
  have hp : 0 < (q:ℚ)-3 := by linarith [show (9:ℚ) ≤ q by exact_mod_cast h]
  rw [← le_sub_iff_add_le', div_le_iff₀ hp]
  unfold anteilRang
  linarith only [hu]

def gesamtRang : ℕ → ℕ
  | 0 => 0
  | j+1 => gesamtRang j + abzugRang j

theorem rang_verlust (n : ℕ) : (n:ℚ) - 19 ≤ ∑ i ∈ range n, anteilRang i := by
  have eq (m : ℕ) : (∑ i ∈ range m, anteilRang i) = (m:ℚ) - gesamtRang m / 1000 := by
    induction m with
    | zero => simp [gesamtRang]
    | succ m ih => rw [sum_range_succ, ih, anteilRang, gesamtRang]; push_cast; ring
  have stop (m : ℕ) (hm : 104 ≤ m) : abzugRang m = 0 := by
    have lt : 5000 / (m-3) < 50 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    unfold abzugRang
    split <;> omega
  have mon : Monotone gesamtRang := monotone_nat_of_le_succ fun i => by
    rw [gesamtRang]
    omega
  have stab (m : ℕ) (hm : 104 ≤ m) : gesamtRang m = gesamtRang 104 := by
    induction hm with
    | refl => rfl
    | step h ih => rw [gesamtRang, stop _ h, ih, Nat.add_zero]
  have limit : gesamtRang 104 ≤ 19000 := by decide +kernel
  have s : gesamtRang n ≤ 19000 := by
    rcases le_total n 104 with h|h
    · exact (mon h).trans limit
    · rwa [stab n h]
  rw [eq]
  linarith only [show (gesamtRang n : ℚ) ≤ 19000 by exact_mod_cast s]

end ZL
