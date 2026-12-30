/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14Lokal

open Finset
namespace Kern.ZN.G14

def wt (e V : X) := if e ⊆ V then 1 else (0 : ℕ)

theorem eq_cnt {E : Family} (edges : ∀ e ∈ E, Finset.card e = 2) (V : X) :
    cnt E V = ∑ e ∈ E, wt e V := by
  simp only [cnt,bit,decide_eq_true_eq,wt,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,
    Nat.mul_one]
  refine congrArg card ?_
  ext e
  simp only [mem_filter,mem_powersetCard]
  grind

theorem weight (S e : X) (s4 : S.card = 4) (e2 : e.card = 2) :
    10 * (∑ V ∈ band S univ 6, wt e V) +
    80 * (∑ V ∈ band S univ 6, wt e (V \ S)) = 360 * wt e S + 90 := by
  have U : (S ∪ e).card + (S ∩ e).card = 6 := by rw [card_union_add_card_inter,s4,e2]
  have sub : (S ∩ e).card ≤ 2 := (card_le_card inter_subset_right).trans e2.le
  have num : (∑ V ∈ band S univ 6, wt e V) =
      (14 - (S ∪ e).card).choose (6 - (S ∪ e).card) := by
    have eq : ((band S univ 6).filter fun V => e ⊆ V) = band (S ∪ e) univ 6 := by
      ext V
      simp only [mem_filter,mem_band,union_subset_iff]
      tauto
    simp only [wt,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,eq]
    rw [card_band (subset_univ _) (by omega),card_univ,Fintype.card_fin]
  by_cases d : Disjoint S e
  · have j : (S ∩ e).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp d,card_empty]
    have n : ¬ e ⊆ S := fun h => by rw [inter_eq_right.mpr h,e2] at j;contradiction
    have f (V : X) : wt e (V \ S) = wt e V := by
      have a : e ⊆ V \ S ↔ e ⊆ V :=
        ⟨fun h => h.trans sdiff_subset,fun h => fun x m =>
          mem_sdiff.mpr ⟨h m,fun l => disjoint_left.mp d l m⟩⟩
      simp only [wt,a]
    simp_rw [f,num,show (S ∪ e).card = 6 by omega,wt,ite_eq_right n]
    decide
  · have z (V : X) : wt e (V \ S) = 0 := by
      refine ite_eq_right (fun m => d (disjoint_left.mpr fun x l g => (mem_sdiff.mp (m g)).2 l))
    simp_rw [z,sum_const_zero,num]
    by_cases h : e ⊆ S
    · rw [union_eq_left.mpr h,s4,wt,ite_eq_left h]; decide
    · have a : (S ∩ e).card ≠ 0 := fun h => d (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h))
      have b : (S ∩ e).card ≠ 2 := by
        intro h2
        have v : S ∩ e = e := eq_of_subset_of_card_le inter_subset_right (by rw [h2,e2])
        exact h (v ▸ (inter_subset_left : S ∩ e ⊆ S))
      rw [show (S ∪ e).card = 5 by omega,wt,ite_eq_right h];decide

theorem cost {E : Family} (edges : ∀ e ∈ E, e.card = 2) (small : E.card ≤ 30)
    (S : X) (s4 : S.card = 4) :
    (∑ V ∈ band S univ 6, right (cnt E V) (cnt E S) (bit (decide (V \ S ∈ E)))) ≤
      ∑ _V ∈ band S univ 6, left (cnt E S) := by
  have swap (V) (hV : V ∈ band S univ 6) :
      bit (decide (V \ S ∈ E)) = cnt E (V \ S) := by
    obtain ⟨m,_,a⟩ := mem_band.mp hV
    have d : (V \ S).card = 2 := by rw [card_sdiff_of_subset m,a,s4]
    have b : powersetCard 2 (V \ S) = {V \ S} := d ▸ powersetCard_self (V \ S)
    rw [cnt,b,sum_singleton]
  have z : (band S univ 6).card = 45 := by
    rw [card_band (subset_univ _) (by omega),card_univ,Fintype.card_fin,s4];decide
  unfold right left
  simp only [← mul_sum]
  apply Nat.mul_le_mul_left
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,z,sum_add_distrib,← mul_sum,← mul_sum,
    sum_congr rfl swap]
  simp_rw [eq_cnt edges]
  rw [sum_comm, sum_comm (s := band S univ 6), mul_sum, mul_sum,← sum_add_distrib]
  have eq := sum_congr (s₁ := E) rfl (fun e he => weight S e s4 (edges e he))
  rw [eq,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

theorem swap (n) (g : X → X → ℕ) :
    (∑ V ∈ powersetCard 6 (univ : X), ∑ S ∈ powersetCard n V, g V S) =
      ∑ S ∈ powersetCard n (univ : X), ∑ V ∈ band S univ 6, g V S := by
  unfold band
  simp_rw [sum_filter]
  rw [sum_comm (s := powersetCard n (univ : X))]
  refine sum_congr rfl fun V _ => ?_
  rw [← sum_filter]
  have eq : ((powersetCard n (univ : X)).filter (· ⊆ V)) = powersetCard n V := by
    ext x; simp [mem_powersetCard,and_comm]
  rw [eq]

theorem rare {E : Family} (edges : ∀ e ∈ E, e.card = 2) (small : E.card ≤ 30) :
    (∑ S ∈ powersetCard 5 (univ : X), B E S) ≤ 913 := by
  have l := sum_le_sum (s := powersetCard 6 (univ : X))
    fun V m => local6 E V (mem_powersetCard.mp m).2
  have b := sum_le_sum (s := powersetCard 4 (univ : X))
    fun S m => cost edges small S (mem_powersetCard.mp m).2
  have cnt5 : (∑ S ∈ powersetCard 5 (univ : X), ∑ _ ∈ band S univ 6, B E S) =
      9 * (∑ S ∈ powersetCard 5 (univ : X), B E S) := by
    rw [mul_sum]
    refine sum_congr rfl fun S m => ?_
    have s5 := (mem_powersetCard.mp m).2
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_band (subset_univ _) (by omega),
      card_univ,Fintype.card_fin,s5,show Nat.choose (14-5) (6-5) = 9 by decide]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,swap,swap,swap,cnt5,sum_const,nsmul_eq_mul,
    Nat.cast_id,card_powersetCard,card_univ,Fintype.card_fin,show Nat.choose 14 6 = 3003 by decide] at l
  omega
end Kern.ZN.G14
