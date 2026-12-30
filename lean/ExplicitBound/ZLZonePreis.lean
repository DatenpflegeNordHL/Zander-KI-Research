/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLZone

open Finset
open scoped BigOperators
namespace ZL
variable {d k B K : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {W X : Finset (Fin d)} {E : Finset (Finset (Fin d))} {b : Fin k} {z : ℚ}

theorem fach_leer (sub : E ⊆ fremd c H W) (hb : b ∈ H) : fach c E b = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨ee,eq⟩ := mem_filter.mp he
  exact (mem_filter.mp (sub ee)).2 (eq.symm ▸ hb)

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem viele (sub : E ⊆ fremd c H W) (hb : b ∈ L) (a : 5 < (auf (fach c E b) X).card) :
    b ∈ tot c L X \ H := by
  have ew : E ⊆ W.powersetCard 2 := sub.trans (filter_subset _ _)
  apply mem_sdiff.mpr
  constructor
  · by_contra x
    exact a.not_ge ((paarTreffer (c := c) ew b X).le.trans (m.beste_le (mem_sdiff.mpr ⟨hb,x⟩)))
  · intro x
    simp [fach_leer sub x,auf] at a

theorem zone_schritt (sub : E ⊆ fremd c H W) (zp : 0 ≤ z) (zl : z ≤ 1)
    (X : Finset (Fin d)) :
    zug X (fun _ => z) (kostenK c L E) ≤
      z^2 * kostenK c L E X + (1-z^2) * (5 * (tot c L X \ H).card) := by
  have ew : E ⊆ W.powersetCard 2 := sub.trans (filter_subset _ _)
  have sum : (∑ b ∈ L, (if b ∈ tot c L X \ H then (5:ℚ) else 0)) = 5 * (tot c L X \ H).card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show tot c L X \ H ⊆ L from sdiff_subset.trans sdiff_subset)]
    simp [mul_comm]
  unfold kostenK
  rw [zug_sum,← sum,mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  apply (zug_kappe (E := fach c E b) (Subset.trans (filter_subset _ _) ew) zp zl X).trans
  gcongr
  · nlinarith
  · split_ifs with a x
    · exact le_rfl
    · exact False.elim (x (m.viele sub hb a))
    · norm_num
    · exact le_rfl

theorem zone_ende (sub : E ⊆ fremd c H W) (arm : Karg K c L W)
    (kh : 18 ≤ K) (xw : X ⊆ W) :
    kostenK c L E X ≤ K * (X.card:ℚ) + 5 * (tot c L X \ H).card := by
  have ew : E ⊆ W.powersetCard 2 := sub.trans (filter_subset _ _)
  by_cases h : 18 ≤ X.card
  · unfold kostenK
    rw [← sum_sdiff (show tot c L X ⊆ L from sdiff_subset)]
    apply add_le_add
    · apply le_trans _ (show (masse c L X:ℚ) ≤ K * (X.card:ℚ) by exact_mod_cast arm _ xw h)
      rw [masse,Nat.cast_sum]
      exact sum_le_sum fun b _ => by
        unfold kappe
        exact_mod_cast (min_le_right 5 _).trans (paarTreffer (c := c) ew b X).le
    · have eq : (∑ b ∈ tot c L X, kappe (fach c E b) X) =
          ∑ b ∈ tot c L X \ H, kappe (fach c E b) X := by
        symm
        apply sum_subset sdiff_subset
        intro b hb h
        have bh : b ∈ H := by simpa [hb] using h
        simp [fach_leer sub bh,kappe,auf]
      rw [eq,mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun _ _ => by unfold kappe; exact_mod_cast min_le_left 5 _
  · have inc : auf E X ⊆ X.powersetCard 2 := by
      intro A ha
      obtain ⟨he,hx⟩ := mem_filter.mp ha
      exact mem_powersetCard.mpr ⟨hx, (mem_powersetCard.mp (ew he)).2⟩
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
