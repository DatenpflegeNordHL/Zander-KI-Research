/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNOben
import TenColors.ZNFrei

open Finset
namespace Kern.ZN
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {t f : Fin k}

theorem cover_rank (h : Eins8 c P L H) (hT : L ∩ H = {t}) (hF : P \ (L ∪ H) = {f})
    (G : Orders 22) {i : ℕ} (i0 : 0 < i) (i20 : i < 20) :
    G.card ≤ freq G (group c (L \ H)) i + freq G (treffer c f) i +
      freq G (group c (H \ L)) i + freq G (treffer c t) i := by
  let A := G.filter (fun p => cut p i ∈ group c (L \ H))
  let F := G.filter (fun p => cut p i ∈ treffer c f)
  let U := G.filter (fun p => cut p i ∈ group c (H \ L))
  let T := G.filter (fun p => cut p i ∈ treffer c t)
  have sub : G ⊆ A ∪ F ∪ U ∪ T := by
    intro p hp
    have o : Offen (cut p i) := offen_iff.mpr (by rw [cut_size p i (by omega)]; omega)
    have m := h.st.farben _ o
    simp only [A,F,U,T,mem_union,mem_filter,hp,true_and,mem_group,mem_treffer,o,mem_sdiff]
    by_cases l : c (cut p i) ∈ L
    · by_cases r : c (cut p i) ∈ H
      · exact .inr (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨l,r⟩))
      · exact .inl (.inl (.inl ⟨l,r⟩))
    · by_cases r : c (cut p i) ∈ H
      · exact .inl (.inr ⟨r,l⟩)
      · have mf : c (cut p i) ∈ P \ (L ∪ H) := mem_sdiff.mpr ⟨m,by simp [l,r]⟩
        exact .inl (.inl (.inr (mem_singleton.mp (hF ▸ mf))))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A F) _)

theorem cover (h : Eins8 c P L H) (hT : L ∩ H = {t}) (hF : P \ (L ∪ H) = {f})
    (G : Orders 22) {w : W} (zero : w 0 = 0) (le : ∀ i : Fin 20, w i ≤ w1 i) :
    ((List.range 20).map w).sum * G.card ≤
    pay G (group c (L \ H)) w 20 + pay G (treffer c f) w 20 +
    pay G (group c (H \ L)) w1 20 + pay G (treffer c t) w1 20 := by
  unfold pay
  rw [list_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : i = 0
  · rw [e,zero,zero_mul]; exact Nat.zero_le _
  have lt := mem_range.mp hi
  have cmp : w i ≤ w1 i := le ⟨i,lt⟩
  refine (Nat.mul_le_mul_left (w i) (cover_rank h hT hF G (by omega) lt)).trans ?_
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ cmp))
    (Nat.mul_le_mul_right _ cmp)

theorem need (h : Eins8 c P L H) (hT : L ∩ H = {t}) (hF : P \ (L ∪ H) = {f})
    {G : Orders 22} (st : Stable G 0 19) (s : Bool)
    (obs : ∀ p ∈ G, cut p 19 ∈ treffer c f ↔ s = true) :
    3301276 * G.card ≤ pay G (group c (H \ L)) w1 20 + pay G (treffer c t) w1 20 := by
  have lower (w : W) (z : Fees) : pay G (group c (L \ H)) w 20 ≤ price z 3 0 19 w * G.card := by
    rw [cut19 h hT]
    exact price_bound h.st sdiff_subset z 3 0 (three h) (by decide) st
  have free := free_bound (h.st.schmal f) st (by decide) obs
  cases s
  · have all := cover h hT hF G (by decide) w_le
    have a := lower w0 z0
    have b := free w0
    rw [sum0] at all
    rw [tab0] at a
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd, free0] at b
    omega
  · have all := cover h hT hF G (w := w1) (by decide) (fun _ => le_rfl)
    have a := lower w1 z1
    have b := free w1
    rw [sum1] at all
    rw [tab1] at a
    simp only [ite_true, Nat.reduceAdd, free1] at b
    omega

end Kern.ZN
