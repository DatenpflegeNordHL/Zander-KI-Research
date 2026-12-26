/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! Edge counts of a three-colored complete graph on 18 points.  The three indicator functions a, y, s live on pairs. -/

open Finset
namespace Common
open scoped Classical

abbrev V := Fin 18
abbrev S := Finset V

/-- Number of edges inside T. -/
noncomputable def nE (g : S → ℕ) (T : S) : ℕ := ∑ p ∈ powersetCard 2 T, g p
/-- Number of edges from x into T. -/
noncomputable def dg (g : S → ℕ) (x : V) (T : S) : ℕ := ∑ i ∈ T, g {x, i}

theorem nE_insert (g : S → ℕ) {x : V} {T : S} (h : x ∉ T) :
    nE g (insert x T) = nE g T + dg g x T := by
  unfold nE dg
  rw [powersetCard_succ_insert h, sum_union, powersetCard_one]
  · congr 1
    rw [sum_image, sum_map]
    · rfl
    · intro p hp q hq e
      have xp : x ∉ p := by
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hp
        exact fun m => h (mem_singleton.mp m ▸ hi)
      have xq : x ∉ q := by
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hq
        exact fun m => h (mem_singleton.mp m ▸ hi)
      rw [← erase_insert xp, ← erase_insert xq]
      exact congrArg (fun s => erase s x) e
  · rw [disjoint_left]
    intro p hp hq
    obtain ⟨q, _, rfl⟩ := mem_image.mp hq
    exact h ((mem_powersetCard.mp hp).1 (mem_insert_self _ _))

theorem nE_empty (g : S → ℕ) : nE g ∅ = 0 := by
  unfold nE; rw [powersetCard_eq_empty.mpr (by simp)]; rfl

theorem nE_def (g : S → ℕ) (T : S) : nE g T = ∑ p ∈ powersetCard 2 T, g p := rfl
theorem dg_def (g : S → ℕ) (x : V) (T : S) : dg g x T = ∑ i ∈ T, g {x, i} := rfl

theorem dg_insert (g : S → ℕ) (x : V) {i : V} {T : S} (h : i ∉ T) :
    dg g x (insert i T) = g {x, i} + dg g x T := sum_insert h

theorem dg_mono (g : S → ℕ) (x : V) {T U : S} (h : T ⊆ U) : dg g x T ≤ dg g x U :=
  sum_le_sum_of_subset h

theorem nE_mono (g : S → ℕ) {T U : S} (h : T ⊆ U) : nE g T ≤ nE g U :=
  sum_le_sum_of_subset (powersetCard_mono h)

theorem nE_erase (g : S → ℕ) {x : V} {T : S} (h : x ∈ T) :
    nE g T = nE g (T.erase x) + dg g x (T.erase x) := by
  rw [← nE_insert g (notMem_erase x T), insert_erase h]

attribute [irreducible] nE dg

/-- Edges inside U together with the edges from X into U are at most all edges. -/
theorem cross (g : S → ℕ) (U X : S) (d : Disjoint U X) :
    nE g U + ∑ x ∈ X, dg g x U ≤ nE g (U ∪ X) := by
  induction X using Finset.induction_on with
  | empty => simp [dg_def]
  | insert x X hx ih =>
    obtain ⟨hU, dX⟩ := disjoint_insert_right.mp d
    rw [sum_insert hx, union_insert, nE_insert g (by simp [hU, hx])]
    have := ih dX
    have := dg_mono g x (subset_union_left : U ⊆ U ∪ X)
    omega

theorem handshake (g : S → ℕ) (T : S) : ∑ x ∈ T, dg g x (T.erase x) = 2 * nE g T := by
  induction T using Finset.induction_on with
  | empty => simp [nE_empty]
  | insert x T hx ih =>
    rw [sum_insert hx, erase_insert hx, nE_insert g hx, mul_add, ← ih]
    have : ∀ i ∈ T, dg g i ((insert x T).erase i) = g {x, i} + dg g i (T.erase i) := by
      intro i hi
      have ne : x ≠ i := fun e => hx (e ▸ hi)
      rw [erase_insert_of_ne ne, dg_insert g i (fun m => hx (mem_of_mem_erase m)), pair_comm]
    rw [sum_congr rfl this, sum_add_distrib]
    rw [← dg_def]
    omega

/-- The data: pairs colored a, y or s; at most five s-edges; every
six-set outside the small family Ex has at most five a-edges or five y-edges. -/
structure World where
  a : S → ℕ
  y : S → ℕ
  s : S → ℕ
  tot : ∀ i j : V, i ≠ j → a {i, j} + y {i, j} + s {i, j} = 1
  few : nE s univ ≤ 5
  Ex : Finset S
  exc : Ex.card ≤ 5
  six : ∀ E ∈ Ex, E.card = 6
  good : ∀ Q : S, Q.card = 6 → Q ∉ Ex → nE a Q ≤ 5 ∨ nE y Q ≤ 5

namespace World
variable (W : World)

def swap : World where
  a := W.y
  y := W.a
  s := W.s
  tot := fun i j h => by have := W.tot i j h; omega
  few := W.few
  Ex := W.Ex
  exc := W.exc
  six := W.six
  good := fun Q h e => (W.good Q h e).symm

theorem dgTot {x : V} {T : S} (h : x ∉ T) : dg W.a x T + dg W.y x T + dg W.s x T = T.card := by
  unfold dg
  rw [← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
  exact sum_congr rfl fun i hi => W.tot x i (fun e => h (e ▸ hi))

theorem nTot (T : S) : nE W.a T + nE W.y T + nE W.s T = T.card.choose 2 := by
  unfold nE
  rw [← sum_add_distrib, ← sum_add_distrib, ← card_powersetCard, card_eq_sum_ones]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
  exact W.tot i j ne

/-- A new point without s-edges into U that creates no exceptional six-set with
five points of U. -/
theorem fresh (U : S) (hU : U.card ≤ 7) :
    ∃ x, x ∉ U ∧ dg W.s x U = 0 ∧ ∀ R ⊆ U, insert x R ∉ W.Ex := by
  by_contra! no
  let B1 := Uᶜ.filter (fun x => dg W.s x U ≠ 0)
  have c1 : B1.card ≤ 5 := by
    have h := cross W.s U Uᶜ disjoint_compl_right
    rw [union_compl] at h
    have := W.few
    have h2 : B1.card ≤ ∑ x ∈ Uᶜ, dg W.s x U := by
      rw [card_eq_sum_ones]
      calc _ ≤ ∑ x ∈ B1, dg W.s x U :=
            sum_le_sum fun x hx => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    omega
  have c2 : (Uᶜ \ B1).card ≤ W.Ex.card := by
    have ch : ∀ x ∈ Uᶜ \ B1, ∃ R ⊆ U, insert x R ∈ W.Ex := by
      intro x hx
      obtain ⟨xu, nb⟩ := mem_sdiff.mp hx
      apply no x (mem_compl.mp xu)
      by_contra h
      exact nb (mem_filter.mpr ⟨xu, h⟩)
    choose! R RU RE using ch
    refine card_le_card_of_injOn (fun x => insert x (R x)) (fun x hx => RE x hx) ?_
    intro x hx z hz e
    have xm : x ∈ insert z (R z) := by
      have : x ∈ insert x (R x) := mem_insert_self _ _
      exact (show insert x (R x) = insert z (R z) from e) ▸ this
    rcases mem_insert.mp xm with h | h
    · exact h
    · exact absurd (RU z hz h) (mem_compl.mp (mem_sdiff.mp hx).1)
  have := W.exc
  have c3 : Uᶜ.card = 18 - U.card := by rw [card_compl, Fintype.card_fin]
  have := card_le_card_sdiff_add_card (s := Uᶜ) (t := B1)
  omega

end World
end Common
