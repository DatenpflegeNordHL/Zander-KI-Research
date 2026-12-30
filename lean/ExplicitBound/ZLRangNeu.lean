/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLPreisFolge
import ExplicitBound.ZLZeilen

open Finset
namespace ZL.RangNeu
def werte : List ℕ := [1000, 1000, 1000, 1000, 0, 950, 325, 587, 405, 420, 365, 339,
  310, 286, 265, 246, 230, 215, 202, 191, 180, 170, 161, 153, 145, 138, 132, 126,
  120, 115, 110, 105, 101, 96, 92, 89, 85, 82, 78, 76, 72, 70, 67, 65, 62, 60, 58, 55]

def verl (i : ℕ) := if i < 48 then werte[i]?.getD 0 else abzugRang i
def gew (i : ℕ) : ℚ := 1 - verl i / (1000:ℚ)

theorem frueh {i : ℕ} (h : i < 4) : gew i = 0 := by
  interval_cases i <;> decide +kernel

theorem spaet {i : ℕ} (h : 48 ≤ i) : gew i = anteilRang i := by
  simp [gew, verl, not_lt.mpr h, anteilRang]

theorem klein (i : ℕ) : gew i ≤ 1 := sub_le_self _ (by positivity)

theorem pos (i : ℕ) : 0 ≤ gew i := by
  by_cases h : i < 48
  · have pr : (List.range 48).all (fun j => decide (verl j ≤ 1000)) := by decide +kernel
    have le : verl i ≤ 1000 := of_decide_eq_true (List.all_eq_true.mp pr i (List.mem_range.mpr h))
    unfold gew
    linarith only [show (verl i:ℚ) ≤ 1000 by exact_mod_cast le]
  · rw [spaet (not_lt.mp h)]
    exact anteil_null _

def t : Tafel := ⟨0,48,48,fun _ => 0⟩
def zeile (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => zeile q j + (1000-verl j) * t.gewicht j q

theorem bis (q : ℕ) (h : q < 48) :
    (∑ j ∈ range (q+1), gew j * w j q) ≤ 21/20 := by
  have tab : (List.range 48).all (fun i => decide (zeile i (i+1) ≤ 1050 * t.den)) := by
    decide +kernel
  have z : zeile q (q+1) ≤ 1050 * t.den :=
    of_decide_eq_true (List.all_eq_true.mp tab q (List.mem_range.mpr h))
  have eq (n : ℕ) (hn : n ≤ q+1) :
      (zeile q n : ℚ) = (1000 * (t.den:ℚ)) * ∑ j ∈ range n, gew j * w j q := by
    induction n with
    | zero => simp [zeile]
    | succ n ih =>
      have a : (verl n:ℚ) ≤ 1000 := by
        have := pos n
        unfold gew at this
        linarith
      have b : verl n ≤ 1000 := by exact_mod_cast a
      rw [zeile,Nat.cast_add,Nat.cast_mul,Nat.cast_sub b,t.gew (by omega : n ≤ q) (show q ≤ t.cap from h.le),
        ih (by omega),sum_range_succ,gew]
      push_cast
      ring
  have u : (zeile q (q+1) : ℚ) ≤ 1050 * t.den := by exact_mod_cast z
  have pp : (0:ℚ) < t.den := by exact_mod_cast Nat.factorial_pos t.cap
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 1000 * t.den by positivity)
  rw [← eq _ le_rfl]
  linarith

def kum : ℕ → ℕ
  | 0 => 0
  | j+1 => kum j + verl j
theorem gesamt (n : ℕ) : (n:ℚ) - 13502/1000 ≤ ∑ i ∈ range n, gew i := by
  have eq (m : ℕ) : (∑ i ∈ range m, gew i) = (m:ℚ) - kum m / 1000 := by
    induction m with
    | zero => simp [kum]
    | succ m ih => rw [sum_range_succ, ih, gew, kum]; push_cast; ring
  have stop (m : ℕ) (hm : 104 ≤ m) : verl m = 0 := by
    have lt : 5000 / (m-3) < 50 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    rw [verl,ite_eq_right (by omega : ¬ m < 48)]
    unfold abzugRang
    split <;> omega
  have mon : Monotone kum := monotone_nat_of_le_succ fun i => by
    rw [kum]
    omega
  have stab (m : ℕ) (hm : 104 ≤ m) : kum m = kum 104 := by
    induction hm with
    | refl => rfl
    | step h ih => rw [kum, stop _ h, ih, Nat.add_zero]
  have limit : kum 104 ≤ 13502 := by decide +kernel
  have s : kum n ≤ 13502 := by
    rcases le_total n 104 with h|h
    · exact (mon h).trans limit
    · rwa [stab n h]
  rw [eq]
  linarith only [show (kum n : ℚ) ≤ 13502 by exact_mod_cast s]

end ZL.RangNeu
