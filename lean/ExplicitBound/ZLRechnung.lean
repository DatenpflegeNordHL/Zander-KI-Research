/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLZeilen

open Finset
open scoped BigOperators
namespace ZL.Tafel
variable (t : Tafel) {i q r s M y l : ℕ}

def rechnung (i s M y q : ℕ) : ℚ :=
  (y:ℚ) * ((t.sum i s q : ℚ) / t.den / skala +
    ((max t.cap q : ℕ) + (t.p:ℚ)) * w i (max t.cap q) +
    M * ((t.p:ℚ)+t.n) / t.n.choose i)

theorem gelesen (ir : i ≤ r) (rc : r ≤ t.cap) (cn : t.cap ≤ t.n)
    (test : t.test i r s M y l) : t.rechnung i s M y r ≤ (l:ℚ) / skala := by
  simp only [Tafel.test, decide_eq_true_eq, ← bin_eq] at test
  have pos : (0:ℚ) < t.den := by exact_mod_cast Nat.factorial_pos t.cap
  have sc : (0:ℚ) < skala := by exact_mod_cast (by decide : 0 < skala)
  have binp : (0:ℚ) < t.n.choose i := by
    exact_mod_cast Nat.choose_pos (ir.trans (rc.trans cn))
  have test' := (Nat.cast_le (α := ℚ)).mpr test
  push_cast at test'
  rw [t.gew (ir.trans rc) le_rfl] at test'
  unfold rechnung
  rw [max_eq_left rc]
  field_simp
  linarith only [test']

theorem offen (ic : 5 ≤ t.cap.choose i) (cq : t.cap ≤ q) :
    w i q = 5 / (q.choose i : ℚ) := by
  have h : (5:ℚ) ≤ q.choose i := by exact_mod_cast (ic.trans (Nat.choose_le_choose i cq))
  exact min_eq_right ((div_le_iff₀ (by linarith : 0 < (q.choose i : ℚ))).mpr (by rw [one_mul]; exact h))

theorem schritt {u : ℚ} (ii : 2 ≤ i) (iq : i ≤ q) (ic : 5 ≤ t.cap.choose i)
    (klein : q < t.cap → u ≤ (t.aus s q : ℚ) / skala)
    (gross : u ≤ ((q:ℚ)+1+t.p)/2) :
    t.rechnung i s M y (q+1) + (y * w i q - y * w i (q+1)) * u ≤
      t.rechnung i s M y q := by
  unfold rechnung
  rcases lt_or_ge q t.cap with qc|cq
  · rw [max_eq_left qc, max_eq_left qc.le, t.weiter iq qc]
    have pos : (0:ℚ) < t.den := by exact_mod_cast Nat.factorial_pos t.cap
    rw [add_div, mul_assoc (t.den:ℚ), mul_div_cancel_left₀ _ pos.ne', add_div]
    have cost := mul_le_mul_of_nonneg_left (klein qc)
      (mul_nonneg (Nat.cast_nonneg (α := ℚ) y) (sub_nonneg.mpr (fall iq)))
    simp only [div_eq_mul_inv] at cost ⊢
    linarith only [cost]
  · have cs : t.cap ≤ q+1 := by omega
    rw [max_eq_right cs, max_eq_right cq, Nat.cast_add, Nat.cast_one, t.offen ic cq,
      t.offen ic cs]
    simp only [sum, Nat.sub_eq_zero_of_le cs, Nat.sub_eq_zero_of_le cq, ab, Nat.cast_zero,
      zero_div, zero_add]
    have h := abfall ii iq (by norm_num : (0:ℚ) ≤ 5) gross
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) y)]

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {W : Finset α} {L : Finset β}
  {H : Finset α → Finset β} {f : Finset α → β → ℚ} {g : Finset α → ℚ}

theorem auswertung (ii : 2 ≤ i) (ir : i ≤ r) (rc : r ≤ t.cap)
    (cn : t.cap ≤ t.n) (wn : W.card = t.n) (ic : 5 ≤ t.cap.choose i)
    (test : t.test i r s M y l)
    (a : Abzug W L H r f (fun q => (y:ℚ) * w i q))
    (basis : ∀ T ∈ W.powersetCard r, ∀ D, erlaubt L H s T D → g T ≤ ∑ b ∈ L \ D, f T b)
    (halb : ∀ X ⊆ W, r ≤ X.card → 2 * (H X).card ≤ X.card + t.p)
    (ausf : ∀ q, r ≤ q → q < t.cap →
      (𝔼 T ∈ W.powersetCard (q+1), ausfall H s T) ≤ (t.aus s q : ℚ) / skala)
    (ende : rest L r f W (H W) ≤ y * (M * ((t.p:ℚ)+t.n) / t.n.choose i)) :
    (𝔼 T ∈ W.powersetCard r, g T) ≤ (l:ℚ) / skala := by
  have rw' := rc.trans (cn.trans wn.ge)
  apply le_trans _ (t.gelesen ir rc cn test)
  apply a.summe rw' basis
  · have bound : ausfall H s W ≤ (t.n:ℚ) + t.p := by
      unfold ausfall
      have := halb W (Subset.refl _) rw'
      exact_mod_cast (show (H W).card - s ≤ t.n + t.p by omega)
    rw [wn]
    unfold rechnung
    simp only [max_eq_right cn, sum, Nat.sub_eq_zero_of_le cn, ab, Nat.cast_zero, zero_div, zero_add]
    have h := mul_le_mul_of_nonneg_left bound (a.pos t.n (rc.trans cn) wn.ge)
    linarith only [h, ende]
  · intro q rq qw
    apply t.schritt ii (ir.trans rq) ic (ausf q rq)
    apply expect_le (powersetCard_nonempty.mpr qw)
    intro X hx
    obtain ⟨xw, eq⟩ := mem_powersetCard.mp hx
    have := halb X xw (by omega)
    rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2)]
    unfold ausfall
    exact_mod_cast (show ((H X).card - s)*2 ≤ q+1+t.p by omega)

end ZL.Tafel
