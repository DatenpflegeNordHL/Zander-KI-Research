/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM20ZAlle

open Finset
namespace Kern.ZN.M20
variable {k : ℕ} {c : Finset (Fin 20) → Fin k} {P L H A D : Finset (Fin k)} {f : Fin k}
    {q r m : ℕ} {G : Orders 20}

structure Data (c : Finset (Fin 20) → Fin k) (P L H : Finset (Fin k)) (f : Fin k) : Prop where
  st : System c P L H
  cl : L.card = 7
  ch : H.card = 6
  cs : (L ∩ H).card = 4
  hf : P \ (L ∪ H) = {f}
  cap : ∀ X, Offen X → c X ∈ H \ L → 7 ≤ X.card
  high : ∀ X, Offen X → 18 ≤ X.card → c X ∈ H

def score (c : Finset (Fin 20) → Fin k) (L H D : Finset (Fin k)) (q : ℕ) (G : Orders 20) :=
  (base + charge q (x q) (x q)) * G.card ≤
    pay G (group c (H \ L)) w 21 + pay G (group c (L ∩ H)) w 21 + pay G (group c D) (x q) 21

theorem short {M : Fam 20} (u : W) (hr : r ≤ 21)
    (miss : ∀ p ∈ G, ∀ i, r ≤ i → i ≤ 20 → cut p i ∉ M) :
    pay G M u 21 = pay G M u r := by
  symm
  refine sum_subset (range_mono hr) fun i hi lo => ?_
  have ri : r ≤ i := by simp at lo;omega
  have z : freq G M i = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp =>
    miss p hp i ri (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [z,mul_zero]

theorem Data.low (h : Data c P L H f) (g : good q r m) (sa : A ⊆ L)
    (ca : A.card = num q) (st : Stable G 0 r)
    (late : ∀ p ∈ G, ∀ i, r < i → i ≤ 20 → cut p i ∉ group c A)
    (obs : ∀ p ∈ G, cut p r ∈ group c A ↔ m=1) :
    pay G (group c A) (v q r m) 21 ≤ cost q r m * G.card := by
  have rd := g.2.1
  unfold cost
  by_cases a : m=1
  · rw [ite_eq_left a,short _ (r := r+1) (by omega) late]
    have two : A.card = 2 := by rw [ca,num,ite_eq_right];unfold good at g;omega
    refine by_groups (fun p => c (cut p r)) fun t => ?_
    let E := G.filter (fun p => c (cut p r) = t)
    let u := rest (z q r m) 1 0 r (v q r m)
    change pay E _ _ (r+1) ≤ (charge r _ u + price _ 1 _ _ u + _) * E.card
    by_cases present : E.Nonempty
    · obtain ⟨p,hp⟩ := present
      have ta : t ∈ A := by
        obtain ⟨j,e⟩ := mem_filter.mp hp
        rw [← e]
        exact (mem_group.mp ((obs p j).mpr a)).2
      have se : Stable E 0 r := by
        intro j hj l eq
        obtain ⟨jG,e⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨st j jG l eq,by rwa [← eq _ (.inr le_rfl)]⟩
      have b := mark (G := E) (v := u) (w := v q r m) h.st sa ta (by omega : r < 20) se
        (fun j hj => mem_treffer.mpr ⟨(mem_group.mp ((obs j (mem_filter.mp hj).1).mpr a)).1,
          (mem_filter.mp hj).2⟩) (fun _ => min_le_left _ _)
      have e := price_bound (w := u) h.st ((erase_subset t A).trans sa)
        (z q r m) 1 (r+1) (by rw [card_erase_of_mem ta,two]) (by omega : r ≤ 20) se
      unfold pay
      rw [sum_range_succ,Nat.add_mul,Nat.add_mul]
      exact Nat.add_le_add (b.trans (Nat.add_le_add_left e _))
        (Nat.mul_le_mul_left _ (card_filter_le _ _))
    · rw [not_nonempty_iff_eq_empty.mp present,pay_zero]; exact Nat.zero_le _
  · rw [ite_eq_right a,short _ (r := r) (by omega) ?_]
    · exact price_bound h.st sa (z q r m) (num q) 0 ca (by omega) st
    intro p hp i ri hi
    rcases ri.eq_or_lt with rfl|b
    · exact fun hit => a ((obs p hp).mp hit)
    exact late p hp _ b hi

theorem split_score (t : Equiv.Perm (Fin 20) → Fin k)
    (each : ∀ j, score c L H D q (G.filter fun p => t p = j)) : score c L H D q G := by
  have a := sum_le_sum (s := univ) (fun j _ => each j)
  have all : ∀ p ∈ G, t p ∈ univ := fun _ _ => mem_univ _
  unfold score at *
  rw [← mul_sum, ← card_eq_sum_card_fiberwise all,sum_add_distrib,sum_add_distrib,
      ← pay_split t all, ← pay_split t all, ← pay_split t all] at a
  exact a
end Kern.ZN.M20
