/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRang

namespace ZL
def harm : ℕ → ℚ
  | 0 => 0
  | j+1 => harm j + 1 / ((j:ℚ)+1)

theorem harm_mono : Monotone harm := monotone_nat_of_le_succ fun i => by
  rw [harm]
  exact le_add_of_nonneg_right (by positivity)

theorem harm_doppelt (n : ℕ) (hn : 3 ≤ n) :
    harm (2*n) + 1/(4*(n:ℚ)) ≤ harm n + 7/10 := by
  induction hn with
  | refl => norm_num [harm]
  | @step n le ih =>
    have h : (0:ℚ) < n := by exact_mod_cast (show 0 < n from (show 0 < 3 by decide).trans_le le)
    have aux : 1/(2*(n:ℚ)+1) + 1/(2*(n:ℚ)+1+1) + 1/(4*((n:ℚ)+1)) ≤
        1/((n:ℚ)+1) + 1/(4*(n:ℚ)) := by
      rw [show 2*(n:ℚ)+1+1=2*(n+1) by ring]
      field_simp
      linarith
    rw [show 2*n.succ = 2*n+1+1 by omega, harm, harm, harm]
    push_cast
    linarith

theorem harm_schranke {n j : ℕ} (hj : 4 ≤ j) (hn : n ≤ 2^j) :
    harm n ≤ 3/5 + 7/10*(j:ℚ) := by
  apply (harm_mono hn).trans
  clear hn
  induction hj with
  | refl => norm_num [harm]
  | @step j h ih =>
    rw [pow_succ', Nat.cast_succ]
    have big : 3 ≤ 2^j := (show 3 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by omega) h)
    have p : (0:ℚ) ≤ 1 / (4 * ((2^j:ℕ):ℚ)) := by positivity
    linarith only [ih, harm_doppelt (2^j) big, p]

theorem harm_schritt (q : ℕ) (hq : 1 ≤ q) :
    harm q = harm (q-1) + 1 / (q:ℚ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  rw [harm, Nat.succ_sub_one, Nat.cast_succ]

def blockRest (a b z : ℚ) (l q : ℕ) :=
  z + 5*a*(harm (l-1) - harm (q-1)) + 5*b/(q:ℚ) - 5*b/(l:ℚ)

theorem blockSchritt (a b z : ℚ) (l q : ℕ) (hq : 1 ≤ q) :
    blockRest a b z l (q+1) + (5/(q:ℚ) - 5/((q:ℚ)+1)) * (a*((q:ℚ)+1)+b) =
      blockRest a b z l q := by
  have pos : (0:ℚ) < q := by exact_mod_cast hq
  unfold blockRest
  rw [Nat.add_sub_cancel, harm_schritt q hq, Nat.cast_add, Nat.cast_one]
  have e : (5/(q:ℚ) - 5/((q:ℚ)+1)) * (a*((q:ℚ)+1)+b) =
      5*a*(1/(q:ℚ)) + 5*b/q - 5*b/((q:ℚ)+1) := by field_simp; ring
  rw [e]
  ring

end ZL
