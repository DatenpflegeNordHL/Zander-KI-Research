/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRang

open Finset
open scoped BigOperators
namespace ZL
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {X Y : Finset (Fin d)} {b : Fin k}

def punkt (c : Finset (Fin d) → Fin k) (b : Fin k) (X : Finset (Fin d)) : ℚ :=
  if c X = b then 1 else 0

theorem vier_rand (f : ℕ → ℚ) (n : ℕ) (one : ∀ i ≤ n, f i ≤ 1)
    (mid : ∀ i, 2 ≤ i → i + 2 ≤ n → f i ≤ 5 / n.choose 2) :
    (∑ i ∈ range (n+1), f i) ≤ 5 := by
  by_cases small : n ≤ 4
  · apply (sum_le_sum (s := range (n+1)) (g := fun _ => (1:ℚ))
      fun i hi => one i (by have := mem_range.mp hi; omega)).trans
    simp only [sum_const, nsmul_eq_mul, mul_one, card_range]
    exact_mod_cast (show n+1 ≤ 5 by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ n)
  have pay : (m+2) * 5 ≤ (5+m).choose 2 := by
    have e := Nat.two_mul_choose_two (5+m)
    rcases m with _|m
    · decide
    rw [show 5+m.succ-1 = 5+m by omega] at e
    nlinarith
  have sm : (∑ i ∈ range (m+2), f (i+1+1)) ≤ 1 := by
    apply (sum_le_sum (s := range (m+2)) (fun i hi =>
      mid (i+1+1) (by omega) (by have := mem_range.mp hi; omega))).trans
    rw [sum_const, nsmul_eq_mul, card_range, ← mul_div_assoc,
      div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 5+m) :
        (0:ℚ) < (5+m).choose 2), one_mul]
    exact_mod_cast pay
  rw [show 5+m+1=m+2+1+1+1+1 by omega, sum_range_succ, sum_range_succ,
    sum_range_succ', sum_range_succ']
  linarith only [sm, one 0 (by omega), one 1 (by omega),
    one (m+2+1+1) (by omega), one (m+2+1+1+1) (by omega)]

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem innen (xy : X ⊆ Y) (bot : c (Y \ X) = b) (top : c Y = b)
    {i : ℕ} (ii : 2 ≤ i) (ix : i+2 ≤ X.card) :
    (𝔼 T ∈ X.powersetCard i, punkt c b (Y \ T)) ≤ 5 / X.card.choose 2 := by
  let G := (X.powersetCard i).filter fun T => c (Y \ T) = b
  have ort (T) (ht : T ∈ G) : T ⊆ X ∧ T.card = i ∧ c (Y \ T) = b :=
    ⟨(mem_powersetCard.mp (mem_filter.mp ht).1).1, (mem_powersetCard.mp (mem_filter.mp ht).1).2,
      (mem_filter.mp ht).2⟩
  have cmp (U) (hu : U ∈ G) (V) (hv : V ∈ G) (h : Y \ U ⊆ Y \ V) : V ⊆ U :=
    (sdiff_subset_sdiff_iff_subset ((ort U hu).1.trans xy) ((ort V hv).1.trans xy)).mp h
  have le : G.card ≤ 5 := by
    by_contra l
    obtain ⟨A, sub, ac⟩ := exists_subset_card_eq (show 6 ≤ G.card by omega)
    apply m.ganz.frei (Y \ X) Y trivial trivial (bot.trans top.symm)
    refine ⟨A.image (fun U => Y \ U), ?_, ?_, ?_⟩
    · rw [card_image_iff.mpr _, ac]
      exact fun U hu V hv e => Subset.antisymm (cmp V (sub hv) U (sub hu) (Eq.subset e.symm))
        (cmp U (sub hu) V (sub hv) (Eq.subset e))
    · intro Z hz
      obtain ⟨T, ht, rfl⟩ := mem_image.mp hz
      obtain ⟨tx, tc, eq⟩ := ort T (sub ht)
      refine ⟨eq.trans bot.symm, trivial,
        ⟨sdiff_subset_sdiff_right _ tx, fun h => ?_⟩, sdiff_ssubset (tx.trans xy)
        (card_pos.mp (by omega))⟩
      have := card_le_card ((sdiff_subset_sdiff_iff_subset (tx.trans xy) xy).mp h)
      omega
    · intro U hu V hv ne h
      obtain ⟨T, ht, rfl⟩ := mem_image.mp hu
      obtain ⟨R, hr, rfl⟩ := mem_image.mp hv
      have same := eq_of_subset_of_card_le (cmp T (sub ht) R (sub hr) h)
        ((ort T (sub ht)).2.1.le.trans (ort R (sub hr)).2.1.ge)
      exact ne (congrArg (fun Z => Y \ Z) same.symm)
  unfold punkt
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
  apply div_le_div₀ (by norm_num) (by exact_mod_cast le)
    (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ X.card))
    (by exact_mod_cast von_innen ii ix)

theorem fenster (W : Finset (Fin d)) (b : Fin k) : gang W (punkt c b) ≤ 5 := by
  apply gang_letzter _ _ (by norm_num)
  intro Y _ hit
  rw [← gang_spiegel]
  apply gang_letzter _ _ (by norm_num)
  intro X xy bot
  have top : c Y = b := by by_contra h; simp [punkt,h] at hit
  have low : c (Y \ X) = b := by by_contra h; simp [punkt,h] at bot
  apply vier_rand
  · intro i ix
    apply expect_le (powersetCard_nonempty.mpr ix)
    intro T _
    unfold punkt
    split <;> norm_num
  · exact fun _ ii ix => m.innen xy low top ii ix

end Minimal
end ZL
