/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM22

open Finset
namespace Kern.ZN.M22
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

theorem Data.part (h : Data c P L H f) (s : S) (M : Fam 22) (u : W) :
    (∑ t, pay (h.block s t) M u 23) = pay (h.side s) M u 23 :=
  (pay_split (fun p => h.flip.key (rev p)) (fun _ _ => mem_univ _)).symm

theorem Data.count (h : Data c P L H f) (s : S) :
    (∑ t, (h.block s t).card) = (h.side s).card :=
  (card_eq_sum_card_fiberwise (f := fun p => h.flip.key (rev p)) (fun _ _ => mem_univ _)).symm

theorem Data.half (h : Data c P L H f) :
    (∑ s, ∑ t, h.a s t) ≤ ∑ s, ∑ t, cost s * (h.block s t).card := by
  refine sum_le_sum fun s _ => ?_
  unfold Data.a
  rw [h.part,← mul_sum,h.count]
  exact h.low s

theorem Data.common (h : Data c P L H f) :
    (∑ s, ∑ t, pay (h.block s t) (group c (L ∩ H)) w 23) ≤
      total * (univ : Orders 22).card := by
  simp_rw [h.part]
  have z : (∑ s, pay (h.side s) (group c (L ∩ H)) w 23) =
      pay univ (group c (L ∩ H)) w 23 :=
    (pay_split h.key (fun _ _ => mem_univ _)).symm
  rw [z]
  change masse _ w ≤ _
  rw [← mass_group]
  have each (j) (hj : j ∈ L ∩ H) :
      masse (treffer c j) w ≤ hoechst 1 w [0] [22] * (univ : Orders 22).card := by
    obtain ⟨l,r⟩ := mem_inter.mp hj
    have b := masse_le 1 w (A := [0]) (B := [22]) (h.st.schmal j)
      (by simp) (by simp [l]) (by simp) (by simp [r])
    rwa [one_mul] at b
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,h.cs,← Nat.mul_assoc,narrow]

theorem Data.exclude (h : Data c P L H f) : False := by
  have b := sum_le_sum (s := univ) (fun s _ =>
    sum_le_sum (s := univ) (fun t _ => h.bill s t))
  have card : (∑ s, ∑ t, (h.block s t).card) = (univ : Orders 22).card := by
    simp_rw [h.count]
    exact (card_eq_sum_card_fiberwise (f := h.key) (fun _ _ => mem_univ _)).symm
  have upper : (∑ s, ∑ t, h.flip.a t s) ≤ ∑ s, ∑ t, cost t * (h.block s t).card := by
    rw [sum_comm, sum_comm (f := fun s t => cost t * (h.block s t).card)]
    refine h.flip.half.trans ?_
    have f (s t) : (h.flip.block t s).card = (h.block s t).card := by
      rw [← h.mirror,card_image_of_injective _ (Function.LeftInverse.injective rev_rev)]
    simp_rw [f]
    exact le_rfl
  have lower := h.half
  have shared := h.common
  have pos : 0 < (univ : Orders 22).card := card_pos.mpr univ_nonempty
  have tt : (∑ s, ∑ t, total * (h.block s t).card) = total * (univ : Orders 22).card := by
    simp_rw [← mul_sum,card]
  simp only [Nat.add_mul,one_mul,sum_add_distrib,card,tt] at b
  omega

theorem result : Innen 10 22 6 3 := by
  intro k c P L H st cp cl ch cs old high
  have one : (P \ (L ∪ H)).card = 1 := by
    rw [card_sdiff_of_subset (union_subset st.teilL st.teilH)]
    have := card_union_add_card_inter L H
    omega
  obtain ⟨f,hf⟩ := card_eq_one.mp one
  exact Data.exclude (c := c) (P := P) (L := L) (H := H) (f := f) ⟨st,cp,cl,ch,cs,hf,old,high⟩
end Kern.ZN.M22
