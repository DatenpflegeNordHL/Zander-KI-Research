/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLStetig
import ExplicitBound.ZLKappen

open Finset
open scoped BigOperators
namespace ZL
variable {d k B K : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {W X : Finset (Fin d)} {E : Finset (Finset (Fin d))} {b : Fin k} {z : ℚ}

def kostenK (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (E : Finset (Finset (Fin d)))
    (X : Finset (Fin d)) := ∑ b ∈ L, kappe (fach c E b) X

theorem zug_paare (sub : E ⊆ W.powersetCard 2) (X : Finset (Fin d)) (z : ℚ) :
    zug X (fun _ => z) (fun T => ((auf E T).card : ℚ)) = z^2 * (auf E X).card := by
  have eq : zug X (fun _ => z) (fun T => ((auf E T).card : ℚ)) =
      zug X (fun _ => z) (fun T => ∑ e ∈ auf E X, if e ⊆ T then (1:ℚ) else 0) := by
    refine zug_congr _ fun T tx => ?_
    have aux : (auf E X).filter (fun e => e ⊆ T) = auf E T := by
      ext e
      simp only [auf, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans tx⟩,h.2⟩⟩
    rw [← sum_filter,aux]
    simp
  rw [eq,zug_sum]
  have einst (e) (he : e ∈ auf E X) :
      zug X (fun _ => z) (fun T => if e ⊆ T then 1 else 0) = z^2 := by
    obtain ⟨ee,ex⟩ := mem_filter.mp he
    rw [zug_enthaelt ex, prod_const, (mem_powersetCard.mp (sub ee)).2]
  rw [sum_congr rfl einst,sum_const,nsmul_eq_mul,mul_comm]

theorem zug_kappe (sub : E ⊆ W.powersetCard 2) (zp : 0 ≤ z) (zl : z ≤ 1) (X : Finset (Fin d)) :
    zug X (fun _ => z) (kappe E) ≤ z^2 * kappe E X +
      (1-z^2) * (if 5 < (auf E X).card then 5 else 0) := by
  have hz : Zul X (fun _ => z) := fun _ _ => ⟨zp,zl⟩
  split_ifs with h
  · have eq : kappe E X = 5 := by simp [kappe, min_eq_left h.le]
    rw [eq, show z^2 * 5 + (1-z^2) * 5 = 5 by ring, ← zug_const X (fun _ => z) 5]
    exact hz.mono fun _ _ => by unfold kappe; exact_mod_cast min_le_left 5 _
  · rw [mul_zero,add_zero, show kappe E X = ((auf E X).card:ℚ) by simp [kappe,min_eq_right (not_lt.mp h)],← zug_paare sub]
    exact hz.mono fun _ _ => by unfold kappe; exact_mod_cast min_le_right 5 _

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem zug_schritt (sub : E ⊆ W.powersetCard 2) (zp : 0 ≤ z) (zl : z ≤ 1)
    (X : Finset (Fin d)) :
    zug X (fun _ => z) (kostenK c L E) ≤
      z^2 * kostenK c L E X + (1-z^2) * (5 * (tot c L X).card) := by
  have sum : (∑ b ∈ L, (if b ∈ tot c L X then (5:ℚ) else 0)) = 5 * (tot c L X).card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show tot c L X ⊆ L from sdiff_subset)]
    simp [mul_comm]
  unfold kostenK
  rw [zug_sum,← sum,mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  apply (zug_kappe (E := fach c E b) (Subset.trans (filter_subset _ _) sub) zp zl X).trans
  gcongr
  · nlinarith
  · split_ifs with a x
    · exact le_rfl
    · exact False.elim (a.not_ge ((paarTreffer (c := c) sub b X).le.trans
        (m.beste_le (mem_sdiff.mpr ⟨hb,x⟩))))
    · norm_num
    · exact le_rfl

theorem kosten_ende (sub : E ⊆ W.powersetCard 2) (arm : Karg K c L W)
    (kh : 18 ≤ K) (xw : X ⊆ W) :
    kostenK c L E X ≤ K * (X.card:ℚ) + 5 * (tot c L X).card := by
  by_cases h : 18 ≤ X.card
  · unfold kostenK
    rw [← sum_sdiff (show tot c L X ⊆ L from sdiff_subset)]
    apply add_le_add
    · apply le_trans _ (show (masse c L X:ℚ) ≤ K * (X.card:ℚ) by exact_mod_cast arm _ xw h)
      rw [masse,Nat.cast_sum]
      exact sum_le_sum fun b _ => by
        unfold kappe
        exact_mod_cast (min_le_right 5 _).trans (paarTreffer (c := c) sub b X).le
    · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun _ _ => by unfold kappe; exact_mod_cast min_le_left 5 _
  · have inc : auf E X ⊆ X.powersetCard 2 := by
      intro A ha
      obtain ⟨he,hx⟩ := mem_filter.mp ha
      exact mem_powersetCard.mpr ⟨hx, (mem_powersetCard.mp (sub he)).2⟩
    have le : (auf E X).card ≤ K * X.card := by
      apply (card_le_card inc).trans
      rw [card_powersetCard]
      have := Nat.two_mul_choose_two X.card
      have m1 := Nat.mul_le_mul_right X.card (show X.card-1 ≤ K by omega)
      rw [mul_comm (X.card-1)] at m1
      omega
    have eq : (auf E X).card = ∑ b ∈ L, (auf (fach c E b) X).card := by
      rw [card_eq_sum_card_fiberwise (f := c) (t := L) (fun e he =>
        m.paar (mem_powersetCard.mp (inc he)).2)]
      apply sum_congr rfl
      intro b _
      congr 1
      ext e
      simp only [auf,fach,mem_filter,and_right_comm]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (show ((auf E X).card:ℚ) ≤ K * (X.card:ℚ) by exact_mod_cast le)
    rw [eq, Nat.cast_sum]
    exact sum_le_sum fun _ _ => by unfold kappe; exact_mod_cast min_le_right 5 _

end Minimal
end ZL
