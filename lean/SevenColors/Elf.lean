/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Graph17
import Batteries.Tactic.OpenPrivate

/-! The incidence count 969 > 5·153 + 193 on twenty-one points, for an arbitrary predicate
"blue".  Nothing here refers to a colouring. -/

open Finset
namespace Kern
variable {d : ℕ}

/-- Bound on `i+8` points for sets of size `2+j` through a fixed pair, from five on eight points. -/
def schranke (j : ℕ) : ℕ → ℕ
  | 0 => 5
  | i+1 => (i+7) * schranke j i / (i+7-j)

/-- **Deletion.**  A set of size `2+j` through `Q` survives the deletion of `|Y|-2-j` points of
`Y` outside `Q`. -/
theorem loeschen {j : ℕ} (hj : j ≤ 6) {F : Finset (Finset (Fin d))} {Q Z : Finset (Fin d)}
    (cQ : Q.card = 2) (hF : ∀ T ∈ F, Q ⊆ T ∧ T.card = 2 + j)
    (lok : ∀ O ⊆ Z, Q ⊆ O → O.card = 8 → (F.filter (· ⊆ O)).card ≤ 5) (i : ℕ) :
    ∀ Y ⊆ Z, Q ⊆ Y → Y.card = i + 8 → (F.filter (· ⊆ Y)).card ≤ schranke j i := by
  induction i with
  | zero => exact fun Y YZ QY cY => lok Y YZ QY (by omega)
  | succ i ih =>
    intro Y YZ QY cY
    have cD : (Y \ Q).card = i + 7 := by rw [card_sdiff_of_subset QY]; omega
    have swap := count_swap (Y \ Q) (F.filter (· ⊆ Y)) fun x T => x ∉ T
    have rechts : ∀ T ∈ F.filter (· ⊆ Y), ((Y \ Q).filter (· ∉ T)).card = i + 7 - j := by
      intro T hT
      obtain ⟨TF, TY⟩ := mem_filter.mp hT
      obtain ⟨QT, cT⟩ := hF T TF
      have : (Y \ Q).filter (· ∉ T) = Y \ T := by
        ext x
        simp only [mem_filter, mem_sdiff]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun q => h.2 (QT q)⟩, h.2⟩⟩
      rw [this, card_sdiff_of_subset TY]
      omega
    rw [sum_const_nat rechts] at swap
    have links : ∑ x ∈ Y \ Q, ((F.filter (· ⊆ Y)).filter (x ∉ ·)).card ≤
        (Y \ Q).card * schranke j i := by
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      obtain ⟨xY, xQ⟩ := mem_sdiff.mp hx
      refine le_trans (card_le_card fun T hT => ?_) (ih (Y.erase x) ((erase_subset _ _).trans YZ)
        (subset_erase.mpr ⟨QY, xQ⟩) (by rw [card_erase_of_mem xY]; omega))
      simp only [mem_filter] at hT ⊢
      exact ⟨hT.1.1, subset_erase.mpr ⟨hT.1.2, hT.2⟩⟩
    rw [swap, cD] at links
    rw [schranke, Nat.le_div_iff_mul_le (by omega)]
    exact links

theorem schranke_drei : schranke 1 13 = 5 := by decide +kernel
theorem schranke_fuenf : schranke 3 13 = 193 := by decide +kernel

variable {B : Finset (Fin d) → Prop} [DecidablePred B] {Z : Finset (Fin d)}

open private lokal from SevenColors.Graph17 in
/-- **Eleven missing incidences.**  The nonblue pairs of `Z` are the edges.  Every four-set
contains an edge, on any eight points at most five nonblue triples and five nonblue five-sets
contain a given edge, and the blue sets strictly inside a blue five-set have width at most five.
On twenty-one points this is impossible. -/
theorem elf (cZ : Z.card = 21)
    (vier : ∀ S ⊆ Z, S.card = 4 → ∃ Q ⊆ S, Q.card = 2 ∧ ¬ B Q)
    (lok : ∀ r, r = 3 ∨ r = 5 → ∀ Q O, Q ⊆ O → O ⊆ Z → Q.card = 2 → O.card = 8 → ¬ B Q →
      (((Unblau B Z r).filter (Q ⊆ ·)).filter (· ⊆ O)).card ≤ 5)
    (blau : ∀ W ⊆ Z, W.card = 5 → B W → ∀ F : Finset (Finset (Fin d)),
      (∀ x ∈ F, B x ∧ x ≠ ∅ ∧ x ⊂ W) → IsAntichain (· ⊆ ·) (F : Set (Finset (Fin d))) →
        F.card ≤ 5) : False := by
  set E := Unblau B Z 2 with hE
  set K := powersetCard 5 Z with hK
  have kE {Q} (h : Q ∈ E) : Q ⊆ Z ∧ Q.card = 2 ∧ ¬ B Q :=
    ⟨(mem_unblau.mp h).1.1, (mem_unblau.mp h).1.2, (mem_unblau.mp h).2⟩
  have durch (r j : ℕ) (hr : r = 3 ∨ r = 5) (e : r = 2 + j) (Q) (hQ : Q ∈ E) :
      ((Unblau B Z r).filter (Q ⊆ ·)).card ≤ schranke j 13 := by
    obtain ⟨QZ, cQ, nQ⟩ := kE hQ
    have := loeschen (j := j) (by omega) (F := (Unblau B Z r).filter (Q ⊆ ·)) cQ (fun T hT => by
        obtain ⟨a, b⟩ := mem_filter.mp hT
        exact ⟨b, by rw [(mem_unblau.mp a).1.2, e]⟩)
      (fun O OZ QO cO => lok r hr Q O QO OZ cQ cO nQ) 13 Z (Subset.refl _) QZ (by omega)
    rwa [filter_true_of_mem fun T hT => (mem_unblau.mp (mem_filter.mp hT).1).1.1] at this
  let e := fun W : Finset (Fin d) => (E.filter (· ⊆ W)).card
  let m := fun W : Finset (Fin d) => ∑ T ∈ (Unblau B Z 3).filter (· ⊆ W), e T
  -- e ≤ m + e·I on every five-set
  have punkt : ∑ W ∈ K, e W ≤ ∑ W ∈ K, (m W + if B W then 0 else e W) := by
    refine sum_le_sum fun W hW => ?_
    obtain ⟨WZ, cW⟩ := mem_powersetCard.mp hW
    by_cases bW : B W
    · have l := lokal WZ cW vier (blau W WZ cW)
      change e W * e W + 25 ≤ 5 * e W + 5 * m W + 10 * (if B W then 0 else e W) at l
      simp only [bW, ite_true] at l ⊢
      zify at l ⊢
      nlinarith [sq_nonneg ((e W : ℤ) - 5)]
    · simp [bW]
  rw [sum_add_distrib] at punkt
  have s1 : ∑ W ∈ K, e W = E.card * 969 := by
    rw [← sum_const_nat (m := 969) (s := E) (f := fun Q => (K.filter (Q ⊆ ·)).card)]
    · exact count_swap K E fun W Q => Q ⊆ W
    · intro Q hQ
      obtain ⟨a, b, _⟩ := kE hQ
      change (band Q Z 5).card = _
      rw [card_band a (by omega), cZ, b]; rfl
  have s2 : ∑ W ∈ K, m W ≤ 153 * (E.card * 5) := by
    have t : ∑ W ∈ K, m W = ∑ T ∈ Unblau B Z 3, 153 * e T := by
      simp only [m, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨⟨a, b⟩, _⟩ := mem_unblau.mp hT
      rw [← sum_filter, sum_const, smul_eq_mul]
      change (band T Z 5).card * _ = _
      rw [card_band a (by omega), cZ, b]; rfl
    rw [t, ← mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    refine (count_swap (Unblau B Z 3) E fun T Q => Q ⊆ T).trans_le ?_
    exact sum_le_card_nsmul _ _ _ fun Q hQ => schranke_drei ▸ durch 3 1 (by omega) rfl Q hQ
  have s3 : ∑ W ∈ K, (if B W then 0 else e W) ≤ E.card * 193 := by
    have t : ∑ W ∈ K, (if B W then 0 else e W) = ∑ W ∈ Unblau B Z 5, e W := by
      rw [Unblau, sum_filter]
      exact sum_congr rfl fun W _ => by by_cases h : B W <;> simp [h]
    rw [t]
    refine (count_swap (Unblau B Z 5) E fun T Q => Q ⊆ T).trans_le ?_
    exact sum_le_card_nsmul _ _ _ fun Q hQ => schranke_fuenf ▸ durch 5 3 (by omega) rfl Q hQ
  have pos : 0 < E.card := by
    obtain ⟨S, SZ, cS⟩ := exists_subset_card_eq (show 4 ≤ Z.card by omega)
    obtain ⟨Q, QS, cQ, nQ⟩ := vier S SZ cS
    exact card_pos.mpr ⟨Q, mem_unblau.mpr ⟨⟨QS.trans SZ, cQ⟩, nQ⟩⟩
  omega

end Kern
