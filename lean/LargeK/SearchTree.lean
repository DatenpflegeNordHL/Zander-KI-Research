/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Setup

/-! The choice of the cut as a finite tree. The entries (s,e) are anonymous: s is the base level of a
lower witness and e the deadline from which the color is removed. The value e = 13 means that no
removal is used up to level 12. -/
namespace Gross.Halb

abbrev Marke := ℕ × ℕ

/-- For s < t the binomial coefficient is large enough from this block size on. -/
def frist (s t : ℕ) : ℕ :=
  if t = s then 13 else
  if t = s + 1 then s + 6 else
  if t ≤ s + 4 then t + 2 else t + 1

def ertrag (t : ℕ) : List Marke → ℕ
  | [] => 0
  | (_,e) :: l => (if e ≤ t then 5 else 0) + ertrag t l

/-- Run through all repetitions that are still possible. The order of the other marks plays no role. -/
def erneut (t : ℕ) (f : List Marke → Bool) : List Marke → Bool
  | [] => true
  | (s,e) :: l =>
    (decide (e ≤ t) || f ((s, min e (frist s t)) :: l)) &&
    erneut t (fun l' => f ((s,e) :: l')) l

/-- t is the current level, and p contains the units booked so far and the original surcharge.
The credit for removed colors is added only at the cut. -/
def pruefe : ℕ → ℕ → ℕ → List Marke → Bool
  | 0, t, p, l => decide (2*t + 4 ≤ p + ertrag t l)
  | r+1, t, p, l =>
    let g := p + ertrag t l
    decide (2*t + 4 ≤ g) ||
      ((decide (2*t ≤ g) || pruefe r (t+1) (p+3) ((t,13) :: l)) &&
       pruefe r (t+1) p ((0,frist 0 t) :: l) &&
       erneut t (pruefe r (t+1) p) l)

/- Rank zero is treated separately, according to the initial color. -/
set_option maxHeartbeats 3000000 in
theorem test_neu : pruefe 11 1 3 [(0,13)] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem test_alt : pruefe 11 1 4 [(0,13)] = true := by decide +kernel

end Gross.Halb
