/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLBogen
import ExplicitBound.ZLKuerzZahl
import ExplicitBound.ZLVier

open Finset
open scoped BigOperators
namespace ZL
variable {d r : ℕ} {W T : Finset (Fin d)} {E : Finset (Finset (Fin d))}

def zusatz (E : Finset (Finset (Fin d))) : ℚ :=
  3 * (bogen E 3 : ℚ) - 4 * (bogen E 4 : ℚ)

theorem bogen_summe (E : Finset (Finset (Fin d))) (r : ℕ) :
    bogen E r = ∑ e ∈ E, ∑ f ∈ E, if f ≠ e ∧ (e ∪ f).card = r then 1 else 0 := by
  unfold bogen
  refine sum_congr rfl ?_
  intro e _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  ext f
  simp only [mem_filter,mem_erase]
  tauto

theorem bogen_mittel (sub : E ⊆ W.powersetCard 2) (ir : r ≤ 6) (wn : 6 ≤ W.card) :
    (𝔼 T ∈ W.powersetCard 6, (bogen (auf E T) r : ℚ)) =
      (bogen E r : ℚ) * anteil 6 W.card r := by
  have eq (X : Finset (Fin d)) :
      (bogen (auf E X) r : ℚ) = ∑ e ∈ E, ∑ f ∈ E,
        if f ≠ e ∧ (e ∪ f).card = r then (if e ∪ f ⊆ X then (1:ℚ) else 0) else 0 := by
    rw [bogen_summe]
    unfold auf
    simp only [Nat.cast_sum,sum_filter,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    refine sum_congr rfl ?_
    intro e _
    by_cases ex : e ⊆ X
    · rw [ite_eq_left ex]
      refine sum_congr rfl ?_
      intro f _
      simp only [union_subset_iff]
      split_ifs <;> tauto
    · rw [ite_eq_right ex]
      symm
      refine sum_eq_zero ?_
      intro f _
      simp [union_subset_iff,ex]
  simp_rw [eq]
  rw [expect_sum_comm,bogen_summe,Nat.cast_sum,sum_mul]
  refine sum_congr rfl ?_
  intro e he
  rw [expect_sum_comm,Nat.cast_sum,sum_mul]
  refine sum_congr rfl ?_
  intro f hf
  by_cases h : f ≠ e ∧ (e ∪ f).card = r
  · have ew := (mem_powersetCard.mp (sub he)).1
    have fw := (mem_powersetCard.mp (sub hf)).1
    simp only [ite_eq_left h,Nat.cast_one,one_mul]
    rw [einschluss (union_subset ew fw) (h.2.le.trans ir) wn,h.2]
    rfl
  · simp [h]

theorem bogen_total (E : Finset (Finset (Fin d))) :
    bogen E 3 + bogen E 4 ≤ E.card^2 := by
  rw [bogen_summe,bogen_summe,← sum_add_distrib]
  calc
    _ ≤ ∑ _e ∈ E, ∑ _f ∈ E, (1:ℕ) := by
      refine sum_le_sum ?_
      intro e _
      rw [← sum_add_distrib]
      refine sum_le_sum ?_
      intro f _
      split_ifs <;> omega
    _ = _ := by simp [sq]

theorem bogen_grad (sub : E ⊆ W.powersetCard 2) :
    (2 * E.card)^2 ≤ W.card * (bogen E 3 + 2 * E.card) := by
  let g (x : Fin d) := ∑ e ∈ E, if x ∈ e then 1 else (0 : ℕ)
  have hand : ∑ x ∈ W, g x = 2 * E.card := by
    unfold g
    rw [sum_comm]
    have eq (e) (he : e ∈ E) : (∑ x ∈ W, if x ∈ e then 1 else (0 : ℕ)) = 2 := by
      obtain ⟨ew,sz⟩ := mem_powersetCard.mp (sub he)
      rw [← sum_filter,show W.filter (· ∈ e) = e by ext; simp; grind]
      simpa using sz
    rw [sum_congr rfl eq]
    simp [mul_comm]
  have cauchy : (∑ x ∈ W, g x)^2 ≤ W.card * ∑ x ∈ W, (g x)^2 := by
    simpa only [Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s := W) (f := g)
  rw [hand] at cauchy
  apply cauchy.trans
  refine Nat.mul_le_mul_left _ ?_
  have lin : (2 * E.card) = ∑ e ∈ E, ∑ f ∈ E, if f = e then (2:ℕ) else 0 := by
    simp [sum_ite_eq',mul_comm]
  rw [bogen_summe,lin,← sum_add_distrib]
  simp only [g,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro e he
  rw [sum_comm,← sum_add_distrib]
  refine sum_le_sum ?_
  intro f hf
  have ce := (mem_powersetCard.mp (sub he)).2
  have cf := (mem_powersetCard.mp (sub hf)).2
  have count : (∑ x ∈ W, (if x ∈ e then 1 else (0:ℕ)) * (if x ∈ f then 1 else 0))
      ≤ (e ∩ f).card := by
    simp only [ite_mul,one_mul,zero_mul,← ite_and]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact card_le_card fun _ h => mem_inter.mpr (mem_filter.mp h).2
  apply count.trans
  by_cases same : f = e
  · subst f
    simp [ce]
  have lt : e ⊂ e ∪ f := Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_union_left,fun eq => same (eq_of_subset_of_card_le
      (subset_union_right.trans eq.symm.subset) (by omega))⟩
  have bound := card_lt_card lt
  have cardeq := card_union_add_card_inter e f
  by_cases three : (e ∪ f).card = 3
  · simp [same,three]; omega
  · have zero : (e ∩ f).card = 0 := by omega
    simp [zero]
end ZL
