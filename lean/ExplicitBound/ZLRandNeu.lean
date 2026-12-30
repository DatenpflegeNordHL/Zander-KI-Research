/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLAnkerNeu
import ExplicitBound.ZLLokalH

open Finset Kern
open scoped BigOperators
namespace ZL
variable {d k B i n : ℕ} {c : Finset (Fin d) → Fin k} {P L R : Finset (Fin k)}
  {X W : Finset (Fin d)} {b : Fin k}

theorem lebend_rang_neu (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (W : Finset (Fin d))
    (ii : 2 ≤ i) :
    (𝔼 T ∈ W.powersetCard i, zaehlt_neu c (L \ tot c L W) T) ≤ (masse c L W : ℚ) / W.card.choose i := by
  let G := (W.powersetCard i).filter fun X => c X ∈ L \ tot c L W
  have le : G.card ≤ masse c L W := by
    rw [card_eq_sum_card_fiberwise (f := c) (t := L \ tot c L W)
      (fun X (h : X ∈ G) => (mem_filter.mp h).2)]
    apply sum_le_sum
    intro b _
    apply Treffer.le
    have prop (T) (ht : T ∈ G) := mem_powersetCard.mp (mem_filter.mp ht).1
    refine ⟨fun T ht => ⟨(mem_filter.mp ht).2, (prop T (mem_filter.mp ht).1).1⟩,
      fun T ht => ii.trans (prop T (mem_filter.mp ht).1).2.ge, ?_⟩
    exact fun T ht U hu sub => eq_of_subset_of_card_le sub
      ((prop U (mem_filter.mp hu).1).2.le.trans (prop T (mem_filter.mp ht).1).2.ge)
  apply (expect_le_expect (s := W.powersetCard i)
    (g := fun T => if c T ∈ L \ tot c L W then (1:ℚ) else 0) ?_).trans
  · rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)
  intro T _
  unfold zaehlt_neu
  split
  · exact RangNeu.klein _
  · exact le_rfl

theorem rand_bezahlt_neu (h : 34 ≤ n) :
    ((n:ℚ)-7) * (32 * n / n.choose 4) + 32 * (n:ℚ) / n.choose 3 ≤ 82/100 := by
  obtain ⟨_,b,c⟩ := bin234 (show 4 ≤ n by omega)
  rw [b,c]
  have np : (34:ℚ) ≤ n := by exact_mod_cast h
  have n0 : (0:ℚ) < n := by linarith
  have n1 : 0 < (n:ℚ) - 1 := by linarith
  have n2 : 0 < (n:ℚ) - 2 := by linarith
  have n3 : 0 < (n:ℚ) - 3 := by linarith
  field_simp
  have pos : 0 ≤ (n:ℚ)-34 := by linarith
  linarith only [pos, sq_nonneg ((n:ℚ)-34), pow_nonneg pos 3]

theorem rand_summe_neu (h : 34 ≤ n) (f : ℕ → ℚ) (one : ∀ i ≤ n, f i ≤ 1)
    (fr : ∀ i < 4, f i = 0) (bound : ∀ i, 4 ≤ i → i ≤ n → f i ≤ 32*n / (n.choose i : ℚ)) :
    (∑ i ∈ range (n+1), f i) ≤ 382/100 := by
  have inner : (∑ i ∈ range (n-7), f (4+i)) ≤ ((n:ℚ)-7) * (32 * n / n.choose 4) := by
    apply (sum_le_sum (s := range (n-7)) (g := fun _ => 32*n / (n.choose 4 : ℚ)) ?_).trans
    · rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_sub (by omega : 7 ≤ n)]
      norm_num
    intro i hi
    have := mem_range.mp hi
    apply (bound _ (by omega : 4 ≤ 4+i) (by omega)).trans
    exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n))
      (by exact_mod_cast von_innen (by omega : 4 ≤ 4+i) (by omega : 4+i+4 ≤ n))
  have small : (∑ i ∈ range 4, f i) = 0 :=
    sum_eq_zero fun i hi => fr i (by have := mem_range.mp hi; omega)
  have tail := bound (n-3) (by omega) (by omega)
  rw [Nat.choose_symm (show 3 ≤ n by omega)] at tail
  have vorne : (∑ i ∈ range (n-3), f i) ≤ ((n:ℚ)-7) * (32 * n / n.choose 4) := by
    conv_lhs => rw [show n-3 = 4+(n-7) by omega, sum_range_add, small, zero_add]
    exact inner
  conv_lhs => rw [show n+1 = n-3+1+1+1+1 by omega, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ]
  linarith only [vorne, tail, rand_bezahlt_neu h, one (n-3+1) (by omega),
    one (n-3+2) (by omega), one (n-3+3) (by omega)]

theorem randkosten_neu (h : 34 ≤ W.card) (arm : masse c L W ≤ 32 * W.card) :
    gang W (zaehlt_neu c (L \ tot c L W)) ≤ 382/100 := by
  apply rand_summe_neu h
  · intro i ix
    apply expect_le (powersetCard_nonempty.mpr ix)
    intro T _
    unfold zaehlt_neu
    split
    · exact RangNeu.klein _
    · norm_num
  · intro i ii
    apply expect_eq_zero
    intro T ht
    unfold zaehlt_neu
    rw [(mem_powersetCard.mp ht).2, RangNeu.frueh ii, ite_self]
  · intro i ii _
    exact (lebend_rang_neu c L W (by omega : 2 ≤ i)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast arm) (by positivity))

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem lokal_deckt_neu (W : Finset (Fin d)) :
    (W.card:ℚ) - 12502/1000 ≤ 5 * (preisFrueh c L W).card +
      (gang W (zaehlt_neu c (L \ tot c L W)) + 21/20 * (tot c L W).card) := by
  let R := W.powerset.image c ∪ L
  have deck : ∀ X ⊆ W, c X ∈ R := fun X h =>
    mem_union_left _ (mem_image_of_mem c (mem_powerset.mpr h))
  have eq : R \ L = preisFrueh c L W := by
    exact union_sdiff_right _ _
  have g := gang_deckt_neu deck
  rw [gang_zerlegt_neu W c R L subset_union_right, eq, gang_zerlegt_neu W c L (tot c L W) sdiff_subset] at g
  exact g.trans (add_le_add (m.freie_neu _ _) (add_le_add le_rfl (m.alte_neu _ sdiff_subset)))

theorem lokal_neu (arm : 34 ≤ W.card → masse c L W ≤ 32 * W.card) :
    ((tot c L W).card:ℚ) ≤ 19/50 * W.card + 7/2 := by
  by_cases ne : W.Nonempty
  · have eq := m.halb_q ne
    by_cases h : 34 ≤ W.card
    · linarith only [m.lokal_deckt_neu W, randkosten_neu h (arm h), eq, Nat.cast_nonneg (α := ℚ) W.card]
    · have h' : (W.card:ℚ) ≤ 33 := by exact_mod_cast (show W.card ≤ 33 by omega)
      linarith only [h', eq, Nat.cast_nonneg (α := ℚ) (preisFrueh c L W).card]
  · have zero : tot c L W = ∅ := by
      by_cases nd : 0 < d
      · let x : Fin d := ⟨0,nd⟩
        have h := m.verlust (singleton_nonempty x)
        have l := card_le_card (tot_mono (c := c) (L := L)
          (show W ⊆ {x} by rw [not_nonempty_iff_eq_empty.mp ne]; exact empty_subset _))
        rw [card_singleton] at h
        exact card_eq_zero.mp (by omega)
      · have := card_le_card m.ganz.teilL
        have := m.gross
        have := card_le_card (show tot c L W ⊆ L from sdiff_subset)
        exact card_eq_zero.mp (by omega)
    rw [zero, card_empty, Nat.cast_zero]
    positivity

end Minimal
end ZL
