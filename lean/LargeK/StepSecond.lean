/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Total

/-! The step that adds the prescribed point h. -/
open Finset Reduction
namespace Gross
open B

private theorem doppelt {n k t : ℕ} {c : Cube n → Fin k} {X Y : Cube n}
    {F A : Finset (Fin k)} {w : ℕ → Fin k}
    (size : Y.card = X.card + 1 + t) (start : w 0 = c X) (ende : c Y = w (t+1))
    (ok : (∑ b, bedarf c Y F A w t b) + (if w (t+1) ∈ A ∪ namen w t then 2 else 0)
      ≤ ∑ b, wert F A (w 0) b) :
    preis4 c Y (F \ namen w t) (altNeu c Y A (namen w t)) + 2 * Y.card
      ≤ preis4 c X F A + 2 * X.card := by
  have delta : (if c Y ∈ altNeu c Y A (namen w t) then 4 else 0) ≤
      2 * (if w (t+1) ∈ A ∪ namen w t then 2 else 0) := by
    split
    · rename_i h
      have m := mem_union.mpr (altNeu_iff.mp h).1
      rw [ende] at m
      rw [ite_eq_left m]
    · exact Nat.zero_le _
  simp only [bedarf, sum_add_distrib, sum_grund, sum_wert, start] at ok
  have cnt := sum_last w (t+1)
  unfold preis4
  by_cases h : c X ∈ A
  · rw [ite_eq_left h] at ok ⊢
    omega
  · rw [ite_eq_right h] at ok ⊢
    omega

/-- The whole prefix consists of proper subsets of the new set. Its length is also the number of
points that the step uses. -/
theorem schrittZwei : SchrittZwei := by
  intro n k c X W h F A free s dw hx hw m u v
  obtain ⟨j,g⟩ := wahl free dw hx hw m u v
  obtain ⟨t,ht,bill⟩ := g.genug s
  let w := wort c X W h j
  let Y := ziel X W h t
  obtain ⟨tw,ct⟩ := g.block ht
  have sub : insert h X ⊆ Y := subset_union_left
  have cap : Y ⊆ insert h (X ∪ W) := by
    rw [← insert_union]
    exact union_subset_union (Subset.refl _) tw
  have size : Y.card = X.card + 1 + t := by
    have d := disjoint_of_subset_right tw (disjoint_insert_left.mpr ⟨hw,dw⟩)
    rw [show Y = insert h X ∪ teil W t from rfl, card_union_of_disjoint d,
      card_insert_of_notMem hx, ct]
  exact ⟨Y, F \ namen w t, altNeu c Y A (namen w t), sub, cap,
    neuerStand s ((subset_insert _ _).trans sub) (g.mark ht), limit ht,
    doppelt size g.start (g.ende ht) bill⟩

end Gross
