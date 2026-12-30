/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKappen
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset
open scoped BigOperators
namespace ZL
variable {d D r : ℕ} {W e : Finset (Fin d)} {E : Finset (Finset (Fin d))}

def Grad (W : Finset (Fin d)) (E : Finset (Finset (Fin d))) (D : ℕ) : Prop :=
  ∀ x ∈ W, (E.filter fun f => x ∈ f).card ≤ D

def kollision (n r D : ℕ) : ℚ :=
  (2:ℚ) * D * anteil r n 3 + ((n:ℚ) - 2) * D / 2 * anteil r n 4

def doppelt (E : Finset (Finset (Fin d))) (T : Finset (Fin d)) : ℚ :=
  ∑ e ∈ E, ∑ f ∈ E.erase e, if e ∪ f ⊆ T then (1:ℚ) else 0

theorem nachbarn (grad : Grad W E D) (sub : E ⊆ W.powersetCard 2) (he : e ∈ E) :
    ((E.erase e).filter fun f => ¬ Disjoint e f).card ≤ 2 * D ∧
    ((E.erase e).filter fun f => Disjoint e f).card * 2 ≤ (W.card - 2) * D := by
  obtain ⟨ew, ce⟩ := mem_powersetCard.mp (sub he)
  have bound (G : Finset (Finset (Fin d))) (ge : G ⊆ E) (x : Fin d) (xw : x ∈ W) :
      (G.bipartiteBelow (fun f y => y ∈ f) x).card ≤ D :=
    (card_le_card (filter_subset_filter _ ge)).trans (grad x xw)
  constructor
  · rw [← ce, ← Nat.mul_one (((E.erase e).filter fun f => ¬ Disjoint e f).card)]
    apply card_mul_le_card_mul (fun f y => y ∈ f)
    · intro f hf
      obtain ⟨x, xe, xf⟩ := not_disjoint_iff.mp (mem_filter.mp hf).2
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨xe, xf⟩⟩
    · exact fun x hx => bound _ (filter_subset _ _ |>.trans (erase_subset _ _)) x (ew hx)
  · rw [← ce, ← card_sdiff_of_subset ew]
    apply card_mul_le_card_mul (fun f y => y ∈ f)
    · intro f hf
      obtain ⟨hf', dis⟩ := mem_filter.mp hf
      obtain ⟨fw, cf⟩ := mem_powersetCard.mp (sub (mem_of_mem_erase hf'))
      rw [ce, ← cf]
      apply card_le_card
      exact fun _ hx => mem_filter.mpr ⟨mem_sdiff.mpr ⟨fw hx, fun a => disjoint_left.mp dis a hx⟩, hx⟩
    · exact fun x hx => bound _ (filter_subset _ _ |>.trans (erase_subset _ _)) x (mem_sdiff.mp hx).1

theorem zweite (grad : Grad W E D) (sub : E ⊆ W.powersetCard 2) (ir : 4 ≤ r) (rw' : r ≤ W.card) :
    (𝔼 T ∈ W.powersetCard r, doppelt E T) ≤ E.card * kollision W.card r D := by
  unfold doppelt
  rw [expect_sum_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro e he
  rw [expect_sum_comm]
  let freq (f : Finset (Fin d)) : ℚ :=
    𝔼 T ∈ W.powersetCard r, if e ∪ f ⊆ T then (1:ℚ) else 0
  obtain ⟨ew, ce⟩ := mem_powersetCard.mp (sub he)
  obtain ⟨nah, fern⟩ := nachbarn grad sub he
  have split : (∑ f ∈ E.erase e, freq f) =
      (∑ f ∈ (E.erase e).filter (fun f => ¬ Disjoint e f), freq f) +
      ∑ f ∈ (E.erase e).filter (fun f => Disjoint e f), freq f := by
    rw [add_comm, sum_filter_add_sum_filter_not]
  rw [split]
  apply add_le_add
  · refine (sum_le_sum (g := fun _ => anteil r W.card 3) ?_).trans ?_
    · intro f hf
      obtain ⟨diff, fe⟩ := mem_erase.mp (mem_filter.mp hf).1
      have cf := (mem_powersetCard.mp (sub fe)).2
      have lt : e ⊂ e ∪ f := Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_union_left, fun eq => diff (eq_of_subset_of_card_le
          (subset_union_right.trans eq.symm.subset) (by omega))⟩
      have := card_lt_card lt
      exact einschluss_le (by omega : 3 ≤ (e ∪ f).card) (by omega) rw'
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast nah) (by unfold anteil; positivity)
  · refine (sum_le_sum (g := fun _ => anteil r W.card 4) ?_).trans ?_
    · intro f hf
      obtain ⟨fe, dis⟩ := mem_filter.mp hf
      have cf := (mem_powersetCard.mp (sub (mem_of_mem_erase fe))).2
      exact einschluss_le (by rw [card_union_of_disjoint dis, ce, cf] : 4 ≤ (e ∪ f).card) ir rw'
    · rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold anteil; positivity)
      rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2), ← Nat.cast_ofNat (n := 2),
        ← Nat.cast_sub (by omega : 2 ≤ W.card)]
      exact_mod_cast fern

theorem abPreis (E : Finset (Finset (Fin d))) (T : Finset (Fin d)) :
    ((auf E T).card : ℚ) - doppelt E T / 18 ≤ kappe E T := by
  let n := (auf E T).card
  have eq (e : Finset (Fin d)) (he : e ∈ E) :
      (∑ f ∈ E.erase e, if e ∪ f ⊆ T then (1:ℚ) else 0) =
      if e ⊆ T then (n:ℚ) - 1 else 0 := by
    by_cases h : e ⊆ T
    · have h' : (E.erase e).filter (fun f => e ∪ f ⊆ T) = (auf E T).erase e := by
        ext f
        simp [auf, union_subset_iff, h, and_assoc]
      have pos : 1 ≤ n := card_pos.mpr ⟨e, mem_filter.mpr ⟨he,h⟩⟩
      rw [← sum_filter, h', sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem
        (show e ∈ auf E T from mem_filter.mpr ⟨he,h⟩), Nat.cast_sub pos, Nat.cast_one, ite_eq_left h]
    · simp [union_subset_iff, h]
  unfold doppelt kappe
  rw [sum_congr rfl eq, ← sum_filter, sum_const, nsmul_eq_mul]
  change (n:ℚ) - n * ((n:ℚ)-1) / 18 ≤ (↑(min 5 n) : ℚ)
  by_cases sm : n ≤ 5
  · rw [min_eq_right sm]
    by_cases z : n = 0
    · simp [z]
    have hn : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn)) (by norm_num))
  · rw [min_eq_left (by omega)]
    have cost : 0 ≤ ((n:ℚ)-9) * (n-10) := by
      by_cases h : n ≤ 9
      · have hn : (n:ℚ) ≤ 9 := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hn : (10:ℚ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
        exact mul_nonneg (by linarith) (by linarith)
    push_cast
    linarith

theorem kante (grad : Grad W E D) (sub : E ⊆ W.powersetCard 2) (ir : 4 ≤ r) (rw' : r ≤ W.card) :
    E.card * (anteil r W.card 2 - kollision W.card r D / 18) ≤
    𝔼 T ∈ W.powersetCard r, kappe E T := by
  apply le_trans _ (expect_le_expect (s := W.powersetCard r) fun T _ => abPreis E T)
  rw [expect_sub_distrib, paarmittel sub (by omega) rw', mul_sub, ← mul_div_assoc]
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (zweite grad sub ir rw') (by norm_num)) _

end ZL
