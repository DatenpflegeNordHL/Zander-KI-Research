/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Major

/-! A common majority for all clean good six-sets, and the
local facts about six-sets with one or two s-edges. -/

open Finset
namespace Common
open scoped Classical
namespace World
variable (W : World)

theorem edge_zero {g : S → ℕ} {T : S} (h : nE g T = 0) {i j : V} (hi : i ∈ T) (hj : j ∈ T)
    (ne : i ≠ j) : g {i, j} = 0 := by
  have := single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
    (mem_powersetCard.mpr ⟨insert_subset hi (singleton_subset_iff.mpr hj), card_pair ne⟩ :
      ({i, j} : S) ∈ powersetCard 2 T)
  exact Nat.le_zero.mp (this.trans ((nE_def _ _).symm.trans h).le)

/-- A clean six-set extends to a clean 13-set. -/
theorem thirteen {Q : S} (cQ : Q.card = 6) (sQ : nE W.s Q = 0) :
    ∃ M : S, Q ⊆ M ∧ M.card = 13 ∧ nE W.s M = 0 := by
  let E := (powersetCard 2 (univ : S)).filter (fun p => W.s p ≠ 0)
  have cE : E.card ≤ 5 := by
    refine le_trans ?_ W.few
    rw [card_eq_sum_ones, nE_def]
    calc _ ≤ ∑ p ∈ E, W.s p :=
          sum_le_sum fun p hp => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hp).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have ch : ∀ p ∈ E, ∃ x ∈ p, x ∉ Q := by
    intro p hp
    obtain ⟨h, sp⟩ := mem_filter.mp hp
    by_contra! no
    obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp h).2
    exact sp (edge_zero sQ (no i (by simp)) (no j (by simp)) ne)
  choose! x hx xQ using ch
  have cB : (E.image x).card ≤ 5 := card_image_le.trans cE
  have sub : Q ⊆ (E.image x)ᶜ := by
    intro z hz
    rw [mem_compl, mem_image]
    rintro ⟨p, hp, rfl⟩
    exact xQ p hp hz
  obtain ⟨M, QM, MB, cM⟩ := exists_subsuperset_card_eq sub (n := 13) (by omega)
    (by rw [card_compl, Fintype.card_fin]; omega)
  refine ⟨M, QM, cM, (nE_def _ _).trans <| sum_eq_zero fun p hp => ?_⟩
  obtain ⟨pM, cp⟩ := mem_powersetCard.mp hp
  by_contra ne
  have hE : p ∈ E := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, cp⟩, ne⟩
  exact mem_compl.mp (MB (pM (hx p hE))) (mem_image_of_mem x hE)

/-- The color a is the majority: every clean good six-set has at most five y-edges. -/
def Major : Prop := ∀ Q : S, W.Clean Q → nE W.y Q ≤ 5

theorem major_or : W.Major ∨ W.swap.Major := by
  by_contra! h
  unfold Major at h
  push Not at h
  obtain ⟨⟨Q, hQ, yQ⟩, R, hR, aR⟩ := h
  have hR : W.Clean R := hR
  have aR : 5 < nE W.a R := aR
  have yR : nE W.y R ≤ 5 := (W.good R hR.1 hR.2.2).resolve_left (by omega)
  obtain ⟨M, QM, cM, sM⟩ := W.thirteen hQ.1 hQ.2.1
  obtain ⟨N, RN, cN, sN⟩ := W.thirteen hR.1 hR.2.1
  have big : 8 ≤ (M ∩ N).card := by
    have := card_union_add_card_inter M N
    have := card_le_univ (M ∪ N)
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨T, hT, nT⟩ : ∃ T ∈ powersetCard 6 (M ∩ N), T ∉ W.Ex := by
    apply exists_mem_notMem_of_card_lt_card
    rw [card_powersetCard]
    have h1 := Nat.choose_le_choose 6 big
    rw [show Nat.choose 8 6 = 28 by decide] at h1
    have := W.exc
    omega
  obtain ⟨sT, cT⟩ := mem_powersetCard.mp hT
  have TM := sT.trans inter_subset_left
  have TN := sT.trans inter_subset_right
  have h1 := W.connected cN sN _ R T RN TN hR (W.clean_sub sN TN cT nT) rfl yR
  have h2 := W.connected cM sM _ T Q TM QM (W.clean_sub sM TM cT nT) hQ rfl h1
  omega

end World
end Common
