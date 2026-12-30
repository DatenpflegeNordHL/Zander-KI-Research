/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZwoelf
import TenColors.ZNZ12TabAlle
import TenColors.ZNZ12Count

open Finset
namespace Kern.ZN.Z12
open Wort

set_option maxHeartbeats 350000
variable {k : ℕ} {c : X → Fin k} {P L H : Finset (Fin k)}

def names (P L H : Finset (Fin k)) (j : ℕ) :=
  if j = 0 then L ∩ H else if j = 1 then P \ H else H \ L

theorem make (st : System c P L H) (cp : P.card = 10) (ch : H.card = 9)
    (cs : (L ∩ H).card = 8) : Model s c P L H (names P L H) := by
  have b : (H \ L).card = 1 := by rw [Diff,ch,inter_comm,cs]
  have a : (P \ H).card = 1 := by rw [card_sdiff_of_subset st.teilH,cp,ch]
  refine ⟨st,?_,?_,?_,?_,?_⟩
  · intro j
    simp only [names,limit]
    split_ifs <;> simp [cs,a,b]
  · intro j hj
    simp at hj
    subst j
    exact inter_subset_left
  · intro j hj
    simp at hj
    rcases hj with rfl|rfl
    · exact inter_subset_right
    · exact sdiff_subset
  · intro i hi
    by_cases h : i ∈ H
    · by_cases g : i ∈ L
      · exact ⟨0,by decide,mem_inter.mpr ⟨g,h⟩⟩
      · exact ⟨2,by decide,mem_sdiff.mpr ⟨h,g⟩⟩
    · exact ⟨1,by decide,mem_sdiff.mpr ⟨hi,h⟩⟩
  · simp

theorem weights {α : Type} (G : Finset α) (x : α → Word) (d : ℕ)
    (z : 7920 * (G.filter (fun p => x p 2 = 1 ∧ x p 9 = 0)).card ≤
      74 * G.card + 2178 * (G.filter (fun p => x p 2 = 1)).card) :
    (∑ p ∈ G, extra d true (x p)) ≤ ∑ p ∈ G, extra d false (x p) := by
  change (∑ p ∈ G, if x p 2 = 1 ∧ x p 9 = 0 then d * 7920 else 0) ≤
    ∑ p ∈ G, (d * 74 + (if x p 2 = 1 then d * 2178 else 0))
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,sum_const]
  simp only [nsmul_eq_mul,Nat.cast_id]
  have ar (a b c d : ℕ) (u : 7920*a ≤ 74*b+2178*c) :
      a*(d*7920) ≤ b*(d*74) + c*(d*2178) := by
    rw [mul_comm a,mul_comm b,mul_comm c,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_add]
    exact Nat.mul_le_mul_left d u
  exact ar _ _ _ d z

theorem total {x : O → Word} (m : Model s c P L H (names P L H))
    (r : Read s c (names P L H) x) :
    (∑ p : O, extra mult true (x p)) ≤ ∑ p : O, extra mult false (x p) := by
  let A := (powersetCard 2 (univ : X)).filter fun V => c V ∈ P \ H
  let B := (powersetCard 9 (univ : X)).filter fun V => c V ∈ L ∩ H
  have two (V) (h : V ∈ A) := (mem_powersetCard.mp (mem_filter.mp h).1).2
  have nine (V) (h : V ∈ B) := (mem_powersetCard.mp (mem_filter.mp h).1).2
  have small : B.card ≤ 40 := by
    refine le_trans (b := 5 * (L ∩ H).card) ?_ (Nat.mul_le_mul_left 5 (m.small 0))
    refine card_le_mul_card_image_of_maps_to (f := c) (fun _ z => (mem_filter.mp z).2) 5 ?_
    intro t ht
    by_contra! h
    apply m.st.beide _ (mem_inter.mp ht).1 (mem_inter.mp ht).2
    exact sechs_ebene h (fun V v => ⟨(mem_filter.mp v).2,offen_iff.mpr
      (by rw [nine V (mem_filter.mp v).1];decide)⟩) (fun V v => nine V (mem_filter.mp v).1)
  have cutA (p : O) : cut p 2 ∈ A ↔ x p 2 = 1 := by
    have e := (mem_group.mp (r.hit p 2 (by decide))).2
    simp only [A,mem_filter,mem_powersetCard,subset_univ,cut_size p 2 (by decide),true_and]
    unfold names at e
    split_ifs at e with a b
    · exact iff_of_false (fun h => (mem_sdiff.mp h).2 (mem_inter.mp e).2) (by omega)
    · exact iff_of_true e b
    · exact iff_of_false (fun h => (mem_sdiff.mp h).2 (mem_sdiff.mp e).1) b
  have cutB (p : O) : cut p 9 ∈ B ↔ x p 9 = 0 := by
    have e := (mem_group.mp (r.hit p 9 (by decide))).2
    simp only [B,mem_filter,mem_powersetCard,subset_univ,cut_size p 9 (by decide),true_and]
    unfold names at e
    split_ifs at e with a b
    · exact iff_of_true e a
    · exact iff_of_false (fun h => (mem_sdiff.mp e).2 (mem_inter.mp h).2) a
    · exact iff_of_false (fun h => (mem_sdiff.mp e).2 (mem_inter.mp h).1) a
  have z := count two nine small
  have a : freq D A 2 = (D.filter (fun p => x p 2 = 1)).card := by simp only [freq,cutA]
  have b : freq (D.filter fun p => cut p 9 ∈ B) A 2 =
      (D.filter (fun p => x p 2 = 1 ∧ x p 9 = 0)).card := by
    simp only [freq,cutA,cutB,filter_filter,and_comm]
  rw [a,b] at z
  exact weights D x mult z

theorem result : Aus 10 12 8 9 8 := by
  intro k c P L H st cp cl ch cs
  have m := make st cp ch cs
  classical
  have lab (i : Fin k) : ∃ j, i ∈ P → j < s.n ∧ i ∈ names P L H j := by
    by_cases h : i ∈ P
    · obtain ⟨j,hj⟩ := m.cover i h
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using lab
  have a (p : O) (i : ℕ) (hi : i ∈ s.R) : Offen (cut p i) := by
    rw [offen_iff, cut_size _ _ (m.ranks i hi).2.le]
    exact m.ranks i hi
  have b (p : O) := see ok (fun i => f (c (cut p i))) fun i hi =>
    (hf _ (st.farben _ (a p i hi))).1
  choose x h yy using b
  have r : Read s c (names P L H) x := by
    refine ⟨?_,?_⟩
    · intro p i hi
      rw [yy p i hi]
      exact mem_group.mpr ⟨a p i hi,(hf _ (st.farben _ (a p i hi))).2⟩
    · intro p q i hi eq
      rw [yy p i hi,yy q i hi,eq]
  have bill : (∑ p : O, costs s true (x p) E) ≤ ∑ p : O, costs s false (x p) E := by
    refine addAll _ E (fun p => Wort.charge s true (x p)) (fun p => Wort.charge s false (x p)) ?_
    intro z hz
    unfold Wort.charge
    rw [← sum_filter,← sum_filter]
    exact addAll (matchesAt (s:=s) x z) z.fees (fun p => amount s true (x p) z)
      (fun p => amount s false (x p) z) (one m r (List.all_eq_true.mp correct _ hz))
  have contra := Nat.add_le_add bill (total m r)
  rw [← sum_add_distrib,← sum_add_distrib] at contra
  apply contra.not_gt
  refine sum_lt_sum_of_nonempty univ_nonempty fun p _ => ?_
  have t := h p
  rw [testZ] at t
  exact of_decide_eq_true t

end Kern.ZN.Z12
