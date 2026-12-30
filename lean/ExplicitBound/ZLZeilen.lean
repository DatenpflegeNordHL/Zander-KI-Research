/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGrad

namespace ZL
def skala : ℕ := 1000000

def ab (f : ℕ → ℕ) (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => f q + ab f (q+1) j

def w (i q : ℕ) : ℚ := min 1 (5 / (q.choose i : ℚ))

structure Tafel where
  p : ℕ
  n : ℕ
  cap : ℕ
  b : ℕ → ℕ

namespace Tafel
variable (t : Tafel) {i q s : ℕ}

def den := t.cap.factorial

def gewicht (i q : ℕ) : ℕ := min t.den (5 * t.den / bin q i)

def aus (s q : ℕ) : ℕ :=
  let a := (t.p+q)/2
  if s < a then (a-1-s) * skala + t.b (q+1) else 0

def beitrag (i s q : ℕ) : ℕ :=
  (t.gewicht i q - t.gewicht i (q+1)) * t.aus s q

def sum (i s r : ℕ) : ℕ := ab (t.beitrag i s) r (t.cap-r)

def test (i r s M y l : ℕ) : Bool :=
  let n := bin t.n i
  let z := t.sum i s r + t.gewicht i t.cap * (t.p+t.cap) * skala
  decide (y * (z * n + M * (t.p+t.n) * skala * t.den) ≤ l * t.den * n)

def zeile (i : ℕ) : Bool :=
  decide (i < 4) || decide (skala ≤ t.b i) ||
  (decide (i < t.cap) && t.test i i ((t.p+i-1)/2) 600 1 (t.b i))

def geprueft : Bool := ((List.range (t.cap+1)).all t.zeile)

theorem gew (iq : i ≤ q) (qc : q ≤ t.cap) : (t.gewicht i q : ℚ) = t.den * w i q := by
  have pos : (0:ℚ) < q.choose i := by exact_mod_cast Nat.choose_pos iq
  have dv : q.choose i ∣ t.den := by
    apply dvd_trans _ (Nat.factorial_dvd_factorial qc)
    exact ⟨i.factorial * (q-i).factorial, by rw [← Nat.mul_assoc,
      Nat.choose_mul_factorial_mul_factorial iq]⟩
  have div : ((5 * t.den / q.choose i : ℕ) : ℚ) = t.den * (5 / (q.choose i : ℚ)) := by
    rw [← mul_div_assoc, eq_div_iff pos.ne']
    have eq := Nat.div_mul_cancel (dvd_mul_of_dvd_right dv 5)
    rw [Nat.mul_comm 5 t.den] at eq
    rw [Nat.mul_comm 5 t.den, ← Nat.cast_mul, eq]
    push_cast
    rfl
  unfold gewicht w
  rw [← bin_eq, Nat.cast_min, div, mul_min_of_nonneg _ _ (by positivity), mul_one]

theorem fall (iq : i ≤ q) : w i (q+1) ≤ w i q := by
  unfold w
  exact min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num)
    (by exact_mod_cast Nat.choose_pos iq) (by exact_mod_cast Nat.choose_le_choose i (Nat.le_succ q)))

theorem weiter (iq : i ≤ q) (qc : q < t.cap) :
    (t.sum i s q : ℚ) = t.den * (w i q - w i (q+1)) * t.aus s q + t.sum i s (q+1) := by
  have le : t.gewicht i (q+1) ≤ t.gewicht i q := by
    have := mul_le_mul_of_nonneg_left (fall iq) (Nat.cast_nonneg (α := ℚ) t.den)
    rw [← t.gew iq qc.le, ← t.gew (by omega : i ≤ q+1) qc] at this
    exact_mod_cast this
  unfold sum
  rw [show t.cap-q = t.cap-(q+1)+1 by omega, ab, beitrag, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub le, t.gew iq qc.le, t.gew (by omega : i ≤ q+1) qc, mul_sub]

end Tafel
end ZL
