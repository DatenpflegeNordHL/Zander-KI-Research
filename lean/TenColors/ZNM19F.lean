/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM19A

open Finset
namespace Kern.ZN.M19
variable {k : ℕ} {c : Finset (Fin 19) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}
theorem coverR (h : Data c P L H f) (hF : P \ (L ∪ H) = {f})
    (G : Orders 19) {i : ℕ} (i0 : 0 < i) (i20 : i < 19) :
    G.card ≤ freq G (group c (L \ H)) i + freq G (treffer c f) i +
      freq G (group c (H \ L)) i + freq G (group c (L ∩ H)) i := by
  let A := G.filter (fun p => cut p i ∈ group c (L \ H))
  let F := G.filter (fun p => cut p i ∈ treffer c f)
  let U := G.filter (fun p => cut p i ∈ group c (H \ L))
  let T := G.filter (fun p => cut p i ∈ group c (L ∩ H))
  have sub : G ⊆ A ∪ F ∪ U ∪ T := by
    intro p hp
    have o : Offen (cut p i) := offen_iff.mpr (by rw [cut_size p i (by omega)]; omega)
    have m := h.st.farben _ o
    simp only [A,F,U,T,mem_union,mem_filter,hp,true_and,mem_group,mem_treffer,o,mem_sdiff]
    by_cases l : c (cut p i) ∈ L
    · by_cases r : c (cut p i) ∈ H
      · exact .inr (mem_inter.mpr ⟨l,r⟩)
      · exact .inl (.inl (.inl ⟨l,r⟩))
    · by_cases r : c (cut p i) ∈ H
      · exact .inl (.inr ⟨r,l⟩)
      · have mf : c (cut p i) ∈ P \ (L ∪ H) := mem_sdiff.mpr ⟨m,by simp [l,r]⟩
        exact .inl (.inl (.inr (mem_singleton.mp (hF ▸ mf))))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A F) _)

theorem Data.fee (h : Data c P L H f) (s : S) :
    pay (h.side s) (treffer c f) (y s) 20 ≤
      hoechst 1 (y s) (List.range (r s+1)) (endsF s) * (h.side s).card := by
  let G := h.side s
  have ke (p) (hp : p ∈ G) : h.key p = s := (mem_filter.mp hp).2
  have st : Stable G 0 (r s) := fun p hp q eq =>
    mem_filter.mpr ⟨mem_univ _,h.locality (ke p hp) (fun i ri _ => eq i (.inr ri))⟩
  have rd := r_bounds s
  have cutshort : pay G (treffer c f) (y s) (r s + 1) = pay G (treffer c f) (y s) 20 := by
    refine sum_subset (range_mono (by omega)) fun i hi lo => ?_
    have ri : r s < i := by simp at lo;omega
    by_cases small : i ≤ 17
    · have z : freq G (treffer c f) i = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp a => ?_)
        have b := h.info (ke p hp) i ri.le small
        rw [typ,ite_eq_left (mem_treffer.mp a).2,ite_eq_right ri.ne'] at b
        contradiction
      rw [z,mul_zero]
    · have b := (tail0 s ⟨i,mem_range.mp hi⟩ (Nat.lt_of_not_ge small)).1
      change w i = 0 at b
      simp [y,b]
  rw [← cutshort]
  have obs (p) (hp : p ∈ G) : cut p (r s) ∈ treffer c f ↔ decide (mode s = 2) = true := by
    have d := h.info (ke p hp) _ le_rfl rd.2
    rw [ite_eq_left rfl] at d
    have op : Offen (cut p (r s)) := offen_iff.mpr (by rw [cut_size _ _ (by omega)];omega)
    rw [mem_treffer,and_iff_right op,decide_eq_true_eq,← d]
    unfold typ
    split_ifs <;> grind
  have a := free_bound (h.st.schmal f) st (by omega) obs (y s)
  simpa only [decide_eq_true_eq,endsF] using a

theorem Data.bill (h : Data c P L H f) (s : S) :
    (453301 + total + 15755) * (h.side s).card ≤
      pay (h.side s) (group c (H \ L)) w 20 + pay (h.side s) (group c (L ∩ H)) w 20 := by
  let G := h.side s
  have main : ((List.range 20).map (y s)).sum * G.card ≤
      pay G (group c (L \ H)) (v s) 20 + pay G (group c (H \ L)) w 20 +
        pay G (group c (L ∩ H)) w 20 + pay G (treffer c f) (y s) 20 := by
    unfold pay
    rw [list_sum,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have u := mem_range.mp hi
    have wt : y s i ≤ w i := min_le_left _ _
    by_cases small : 17 < i ∨ i = 0
    · have z : w i = 0 := by
        rcases small with small|rfl
        · exact (tail0 s ⟨i,u⟩ small).1
        exact zero.1
      rw [show y s i = 0 by omega,zero_mul]; exact Nat.zero_le _
    have A : y s i * freq G (group c (L \ H)) i ≤ v s i * freq G (group c (L \ H)) i := by
      by_cases good : i < r s ∨ i = r s ∧ mode s = 1
      · have a : y s i ≤ lim s i := min_le_right _ _
        rw [lim,ite_eq_left good] at a
        exact Nat.mul_le_mul_right _ a
      have z : freq G (group c (L \ H)) i = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp a =>
          good (h.allowed (mem_filter.mp hp).2 a (by omega) (by omega)).2)
      rw [z,mul_zero,mul_zero]
    have all := Nat.mul_le_mul_left (y s i) (coverR h h.hf G (i := i) (by omega) (by omega))
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at all
    have T := Nat.mul_le_mul_right (freq G (group c (L ∩ H)) i) wt
    have U := Nat.mul_le_mul_right (freq G (group c (H \ L)) i) wt
    omega
  have b := (Nat.mul_le_mul_right G.card (margin s)).trans main
  rw [Nat.add_mul] at b
  have d := Nat.le_of_add_le_add_right ((show _ ≤ _ from b).trans (Nat.add_le_add_left (h.fee s) _))
  have a := h.low s
  unfold G at d
  simp only [Nat.add_mul] at d ⊢
  omega
end Kern.ZN.M19
