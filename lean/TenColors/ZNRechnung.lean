/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNStufen
import TenColors.ZNPreis14
import TenColors.ZNPreis24

open Finset
namespace Kern.ZN
variable {k d p l h s : ℕ} {c : Finset (Fin d) → Fin k} {P L H S : Finset (Fin k)}

theorem mass_group (c : Finset (Fin d) → Fin k) (w : W) (S : Finset (Fin k)) :
    ∑ i ∈ S, masse (treffer c i) w = masse (group c S) w := by
  induction S using Finset.induction_on with
  | empty => simp [masse,freq,group]
  | @insert t S ht ih =>
    rw [sum_insert ht,ih]
    unfold masse
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [freq_erase _ c (mem_insert_self t S),erase_insert ht,Nat.mul_add]

theorem m_pay (c : Finset (Fin d) → Fin k) (S : Finset (Fin k)) (w : W) :
    masse (group c S) w = pay univ (group c S) w d := by
  have z : freq univ (group c S) d = 0 := by
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ hit => ?_)
    have := (mem_group.mp hit).1.card_lt
    rw [cut_size p d le_rfl] at this
    omega
  unfold masse pay
  rw [sum_range_succ,z,mul_zero,add_zero]

theorem ordinary (st : System c P L H) (w : List ℕ) (len : w.length+1 = d)
    {A B : ℕ}
    (low : masse (group c (L \ H)) (gew w) ≤ A * (univ : Orders d).card)
    (high : masse (group c (H \ L)) (gew w) ≤ B * (univ : Orders d).card)
    (less : A + B + (L ∩ H).card * rolle 1 d false false w true true +
      (P.card+(L ∩ H).card-(L.card+H.card)) * rolle 1 d false false w false false < w.sum) :
    False := by
  let N := (univ : Orders d).card
  have pos : 0 < N := card_pos.mpr univ_nonempty
  have bill := bilanz (c := c) (Q := P) N w len (fun x hx _ => st.farben x hx)
    (fun t => masse (treffer c t) (gew w)) (fun _ _ => (Nat.mul_comm _ _).le)
  have both (X : Finset (Fin k)) (a b : Bool)
      (e : ∀ t ∈ X, decide (t ∈ L) = a ∧ decide (t ∈ H) = b) :
      ∑ t ∈ X, masse (treffer c t) (gew w) ≤ X.card * rolle 1 d false false w a b * N := by
    rw [Nat.mul_assoc]
    refine (sum_le_card_nsmul _ _ (rolle 1 d false false w a b * N) ?_).trans (by simp)
    intro t ht
    have r := rolle_le st 1 w (g₁ := false) (g₂ := false) t (by simp) (by simp)
    rw [one_mul,(e t ht).1,(e t ht).2] at r
    exact r
  have t := both (L ∩ H) true true (by simp)
  have f := both (P \ (L ∪ H)) false false (by simp)
  rw [card_sdiff_of_subset (union_subset st.teilL st.teilH),
    show P.card-(L ∪ H).card = P.card+(L ∩ H).card-(L.card+H.card) by
      have := card_union_add_card_inter L H; omega] at f
  rw [← sum_sdiff (union_subset st.teilL st.teilH), ← sum_sdiff (subset_union_left : L ⊆ L ∪ H),
    ← sum_inter_add_sum_sdiff L H, union_sdiff_left, mass_group c (gew w) (H \ L),
    mass_group c (gew w) (L \ H),Nat.mul_comm N] at bill
  have lt := Nat.mul_lt_mul_of_pos_right less pos
  simp only [Nat.add_mul] at lt
  unfold N at *
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open M14 in
theorem k14 : Aus 9 14 7 7 5 := by
  intro k c P L H st cp cl ch cs
  have a := price_bound (G := univ) (w := gew w) st (S := L \ H) sdiff_subset M14.z0 2 0
    (by rw [Diff,cl,cs]) le_rfl (fun _ _ q _ => mem_univ q)
  have b := price_bound (G := univ) (w := fun i => gew w (14-i)) st.spiegel (S := H \ L)
    sdiff_subset M14.z1 2 0 (by rw [Diff,ch,inter_comm,cs]) le_rfl (fun _ _ q _ => mem_univ q)
  rw [M14.tab0,← m_pay] at a
  rw [M14.tab1,← m_pay,flip_mass] at b
  exact ordinary st w rfl a b (by rw [cp,cl,ch,cs]; decide +kernel)

open M24 in
theorem k24 : Aus 9 24 4 5 1 := by
  intro k c P L H st cp cl ch cs
  have a := price_bound (G := univ) (w := gew w) st (S := L \ H) sdiff_subset M24.z0 3 0
    (by rw [Diff,cl,cs]) le_rfl (fun _ _ q _ => mem_univ q)
  have b := deep_bound (G := univ) (w := fun i => gew w (24-i)) st.spiegel (S := H \ L)
    sdiff_subset M24.z1 4 0 (by rw [Diff,ch,inter_comm,cs]) le_rfl (fun _ _ q _ => mem_univ q)
  rw [M24.tab0,← m_pay] at a
  rw [M24.tab1,← m_pay,flip_mass] at b
  exact ordinary st w rfl a b (by rw [cp,cl,ch,cs]; decide +kernel)
end Kern.ZN
