/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM20A

open Finset
namespace Kern.ZN.M20
variable {k : ℕ} {c : Finset (Fin 20) → Fin k} {P L H A D : Finset (Fin k)} {f : Fin k}
    {q r m : ℕ} {G : Orders 20}

theorem Data.cover (h : Data c P L H f) (eq : A ∪ D = L \ H)
    (G : Orders 20) {i : ℕ} (i0 : 0 < i) (i20 : i < 20) :
    G.card ≤ freq G (group c A) i + freq G (treffer c f) i +
      freq G (group c (H \ L)) i + freq G (group c (L ∩ H)) i + freq G (group c D) i := by
  let B := G.filter (fun p => cut p i ∈ group c A)
  let F := G.filter (fun p => cut p i ∈ treffer c f)
  let U := G.filter (fun p => cut p i ∈ group c (H \ L))
  let T := G.filter (fun p => cut p i ∈ group c (L ∩ H))
  let J := G.filter (fun p => cut p i ∈ group c D)
  have sub : G ⊆ B ∪ F ∪ U ∪ T ∪ J := by
    intro p hp
    have o : Offen (cut p i) := offen_iff.mpr (by rw [cut_size p i (by omega)]; omega)
    have m := h.st.farben _ o
    have e := Finset.ext_iff.mp eq (c (cut p i))
    have d := Finset.ext_iff.mp h.hf (c (cut p i))
    simp only [B,F,U,T,J,mem_union,mem_filter,hp,true_and,mem_group,mem_treffer,o,
      mem_sdiff,mem_inter,mem_singleton] at e d ⊢
    tauto
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le B F) _)

theorem Data.bill (h : Data c P L H f) (g : good q r m) (eq : A ∪ D = L \ H)
    (ca : A.card = num q) (st : Stable G 0 r) (dq : q=0 → D=∅)
    (late : ∀ p ∈ G, ∀ i, r < i → i ≤ 20 → cut p i ∉ group c A ∧ cut p i ∉ treffer c f)
    (dlate : ∀ p ∈ G, ∀ i, q < i → i ≤ 20 → cut p i ∉ group c D)
    (obs : ∀ p ∈ G, cut p r ∈ group c A ↔ m=1)
    (obsF : ∀ p ∈ G, cut p r ∈ treffer c f ↔ m=2) : score c L H D q G := by
  have sa : A ⊆ L := (subset_union_left.trans eq.subset).trans sdiff_subset
  have rd := g.2.1
  have main : ((List.range 21).map (y q r m)).sum * G.card ≤
      pay G (group c A) (v q r m) 21 + pay G (group c (H \ L)) w 21 +
        pay G (group c (L ∩ H)) w 21 + pay G (group c D) (x q) 21 +
        pay G (treffer c f) (y q r m) 21 := by
    unfold pay
    rw [list_sum,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have u := mem_range.mp hi
    have wt : y q r m i ≤ w i := min_le_left _ _
    by_cases small : i = 20 ∨ i = 0
    · have z : w i = 0 := by rcases small with rfl|rfl; exact zero.2; exact zero.1
      rw [show y q r m i = 0 by omega,zero_mul]; exact Nat.zero_le _
    have a : y q r m i * freq G (group c A) i ≤ v q r m i * freq G (group c A) i := by
      by_cases good : i < r ∨ i = r ∧ m = 1
      · have b : y q r m i ≤ lim q r m i := (min_le_right _ _).trans (min_le_left _ _)
        rw [lim,ite_eq_left good] at b
        exact Nat.mul_le_mul_right _ b
      have z : freq G (group c A) i = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp hit => ?_)
        rcases (by omega : i = r ∨ r < i) with rfl|l
        · exact good (.inr ⟨rfl,(obs p hp).mp hit⟩)
        exact (late p hp i l (by omega)).1 hit
      rw [z,mul_zero,mul_zero]
    have d : y q r m i * freq G (group c D) i ≤ x q i * freq G (group c D) i := by
      by_cases good : q ≠ 0 ∧ i ≤ q ∧ ¬(i=r ∧ m=2)
      · have b : y q r m i ≤ ext q r m i := (min_le_right _ _).trans (min_le_right _ _)
        rw [ext,ite_eq_left good] at b
        exact Nat.mul_le_mul_right _ b
      have z : freq G (group c D) i = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp hit => ?_)
        have b := (mem_group.mp hit).2
        apply good
        refine ⟨fun e => ?_,le_of_not_gt (fun l => dlate p hp i l (by omega) hit),?_⟩
        · rw [dq e] at b;exact notMem_empty _ b
        rintro ⟨rfl,e⟩
        have j := ((subset_union_right.trans eq.subset).trans sdiff_subset) b
        rw [(mem_treffer.mp ((obsF p hp).mpr e)).2] at j
        have fl := mem_sdiff.mp (h.hf.symm ▸ (mem_singleton_self f) : f ∈ P \ (L ∪ H))
        exact fl.2 (mem_union_left _ j)
      rw [z,mul_zero,mul_zero]
    have all := Nat.mul_le_mul_left (y q r m i) (h.cover eq G (i := i) (by omega) (by omega))
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add] at all
    have T := Nat.mul_le_mul_right (freq G (group c (L ∩ H)) i) wt
    have U := Nat.mul_le_mul_right (freq G (group c (H \ L)) i) wt
    omega
  have ob (p) (hp : p ∈ G) : cut p r ∈ treffer c f ↔ decide (m=2) = true := by
    rw [decide_eq_true_eq,obsF p hp]
  have F := free_bound (h.st.schmal f) st (by omega) ob (y q r m)
  rw [← short (r := r+1) _ (by omega) (fun p hp i l u => (late p hp i l u).2)] at F
  simp only [decide_eq_true_eq] at F
  have b := margin g
  unfold enough at b
  have z := (Nat.mul_le_mul_right G.card b).trans main
  have a := h.low g sa ca st (fun p hp i l u => (late p hp i l u).1) obs
  unfold score
  rw [Nat.add_mul,Nat.add_mul] at z
  omega
end Kern.ZN.M20
