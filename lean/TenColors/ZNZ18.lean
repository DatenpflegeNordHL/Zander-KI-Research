/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ18F

open Finset
namespace Kern.ZN.Z18
variable {k : ℕ} {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

theorem Data.mirror (h : Data c P L H f) (s t : S) :
    (h.block s t).image rev = h.flip.block t s := by
  ext p
  rw [mem_image]
  constructor
  · rintro ⟨q,g,rfl⟩
    obtain ⟨x,y⟩ := mem_filter.mp g
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,y⟩,?_⟩
    rw [rev_rev]
    have a := h.flip.flip.info (p := q) rfl
    have b : typ (dual (dual c)) L H f q = typ c L H f q := by rw [dual_dual]
    rw [b] at a
    exact uniq a (h.info (mem_filter.mp x).2)
  · intro g
    obtain ⟨x,y⟩ := mem_filter.mp g
    refine ⟨rev p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by
      rw [rev_rev]; exact (mem_filter.mp x).2⟩,rev_rev _⟩
    have a := h.flip.flip.info y
    have b : typ (dual (dual c)) L H f (rev p) = typ c L H f (rev p) := by rw [dual_dual]
    rw [b] at a
    exact uniq (h.info (p := rev p) rfl) a

theorem coverR (h : Data c P L H f) (hF : P \ (L ∪ H) = {f})
    (G : Orders 18) {i : ℕ} (i0 : 0 < i) (i20 : i < 18) :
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

noncomputable def Data.a (h : Data c P L H f) (s t : S) :=
  pay (h.block s t) (group c (L \ H)) (v s) 19

theorem Data.bill (h : Data c P L H f) (s t : S) :
    (net s + net t + total + 14000) * (h.block s t).card ≤
      h.a s t + h.flip.a t s + pay (h.block s t) (group c (L ∩ H)) w 19 := by
  let G := h.block s t
  have main : ((List.range 19).map (y s t)).sum * G.card ≤
      h.a s t + h.flip.a t s + pay G (group c (L ∩ H)) w 19 +
        pay G (treffer c f) (y s t) 19 := by
    unfold Data.a
    rw [← h.mirror,← flip_pay]
    unfold pay
    rw [list_sum,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have u := mem_range.mp hi
    have wt : y s t i ≤ w i := min_le_left _ _
    by_cases b : i = 0 ∨ i = 18
    · have z : w i = 0 := by rcases b with rfl|rfl; exact zero.1;exact zero.2
      rw [show y s t i = 0 by omega,zero_mul]; exact Nat.zero_le _
    have low (j) (l : j ≤ 18) (D : Orders 18) (e : ∀ p ∈ D, h.key p = s)
        (x : ℕ) (u : x ≤ lim s j) :
        x * freq D (group c (L \ H)) j ≤ v s j * freq D (group c (L \ H)) j := by
      by_cases good : j ≤ 15 ∧ (j < r s ∨ j = r s ∧ mode s = 1)
      · rw [lim,ite_eq_left good] at u; exact Nat.mul_le_mul_right _ u
      have z : freq D (group c (L \ H)) j = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp a => good (h.allowed (e p hp) a l))
      rw [z,mul_zero,mul_zero]
    have A := low i (by omega) G (fun _ m => (mem_filter.mp (mem_filter.mp m).1).2)
      (y s t i) ((min_le_right _ _).trans (min_le_left _ _))
    have U : y s t i * freq G (group c (H \ L)) i ≤
        v t (18-i) * freq G (group c (H \ L)) i := by
      have z : freq (h.flip.block t s) (group (dual c) (H \ L)) (18-i) =
          freq G (group c (H \ L)) i := by
        rw [← h.mirror,flip_freq _ _ (by omega),show 18-(18-i)=i by omega]
      rw [← z]
      have p : y s t i ≤ lim t (18-i) := (min_le_right _ _).trans (min_le_right _ _)
      by_cases good : 18-i ≤ 15 ∧ (18-i < r t ∨ 18-i = r t ∧ mode t = 1)
      · rw [lim,ite_eq_left good] at p;exact Nat.mul_le_mul_right _ p
      have z' : freq (h.flip.block t s) (group (dual c) (H \ L)) (18-i) = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun q hq a => good ?_)
        exact h.flip.allowed (mem_filter.mp (mem_filter.mp hq).1).2 a (by omega)
      rw [z',mul_zero,mul_zero]
    have all := Nat.mul_le_mul_left (y s t i) (coverR h h.hf G (i := i) (by omega) (by omega))
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at all
    have T := Nat.mul_le_mul_right (freq G (group c (L ∩ H)) i) wt
    change y s t i * G.card ≤ v s i * freq G (group c (L \ H)) i +
      v t (18-i) * freq G (group c (H \ L)) i + w i * freq G (group c (L ∩ H)) i +
      y s t i * freq G (treffer c f) i
    omega
  have b := (Nat.mul_le_mul_right G.card (show _ ≤ _ from margin s t)).trans main
  rw [Nat.add_mul] at b
  exact Nat.le_of_add_le_add_right (b.trans (Nat.add_le_add_left (h.free s t (y s t)) _))

end Kern.ZN.Z18
