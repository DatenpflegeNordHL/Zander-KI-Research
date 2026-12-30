/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLBlock

open Finset
namespace ZL
variable {B d k j K : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {M : Finset (Fin d)} {F : Finset (Finset (Fin d))}

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem paket (dis : (F : Set (Finset (Fin d))).PairwiseDisjoint id)
    (ne : ∀ X ∈ F, X.Nonempty) (gr : F.card ≤ 2 ^ j) :
    2 * (∑ X ∈ F, wert c L X) ≤ 2 * wert c L (F.biUnion id) + 5 * j * (F.biUnion id).card := by
  induction j generalizing F with
  | zero =>
    rw [pow_zero] at gr
    rcases Nat.eq_zero_or_pos F.card with h|h
    · simp [card_eq_zero.mp h]
    · obtain ⟨X, rfl⟩ := card_eq_one.mp (show F.card = 1 by omega)
      simp
  | succ j ih =>
    by_cases small : F.card ≤ 2^j
    · apply (ih dis ne small).trans
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    rw [pow_succ] at gr
    obtain ⟨A, af, eq⟩ := exists_subset_card_eq (le_of_not_ge small)
    let D := F \ A
    have df : D ⊆ F := sdiff_subset
    have ds : D.card ≤ 2^j := by unfold D; rw [card_sdiff_of_subset af]; omega
    have h₁ := ih (F := A) (dis.subset af) (fun X h => ne X (af h)) eq.le
    have h₂ := ih (F := D) (dis.subset df) (fun X h => ne X (df h)) ds
    have ad : Disjoint (A.biUnion id) (D.biUnion id) := by
      apply (disjoint_biUnion_left _ _ _).mpr
      intro X hx
      apply (disjoint_biUnion_right _ _ _).mpr
      intro Y hy
      exact dis (af hx) (df hy) fun e => (mem_sdiff.mp hy).2 (e ▸ hx)
    have comb : A.biUnion id ∪ D.biUnion id = F.biUnion id := by
      rw [← union_biUnion, show A ∪ D = F from union_sdiff_of_subset af]
    have eqc := card_union_of_disjoint ad
    rw [comb] at eqc
    have both := m.block ad (subset_union_left.trans comb.subset) (subset_union_right.trans comb.subset)
    have pos : F.Nonempty := card_pos.mp (by omega)
    obtain ⟨X, hx⟩ := pos
    have loss := m.verlust (S := F.biUnion id) (biUnion_nonempty.mpr ⟨X, hx, ne X hx⟩)
    have sum : (∑ X ∈ D, wert c L X) + ∑ X ∈ A, wert c L X = ∑ X ∈ F, wert c L X :=
      sum_sdiff af
    rw [← sum, Nat.mul_succ 5 j, Nat.add_mul, eqc, Nat.mul_add (5*j)]
    omega

theorem restarm (K : ℕ) (mn : M.Nonempty) (gr : M.card ≤ 2^j)
    (leicht : masse c L M ≤ 5 * M.card) :
    ∃ U ⊆ M, Arm K c L U ∧ 2 * K * (M.card - U.card) ≤ (20 + 5*j) * M.card := by
  classical
  let teuer (X : Finset (Fin d)) := K * X.card < masse c L X
  have pos (X) (hx : teuer X) : X.Nonempty := by
    by_contra e
    have zero : masse c L X = 0 := by
      apply sum_eq_zero
      intro b _
      obtain ⟨A, h, ha⟩ := maximum c X b
      rw [← ha, card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro Y hy
      exact e ((card_pos.mp (by have := h.gross _ hy; omega : 0 < Y.card)).mono (h.ort _ hy).2)
    unfold teuer at hx
    omega
  let pool := M.powerset.filter teuer
  let gut (G : Finset (Finset (Fin d))) := (G : Set (Finset (Fin d))).PairwiseDisjoint id
  have ne : (pool.powerset.filter gut).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [gut]⟩⟩
  obtain ⟨G, hg, maximal⟩ := exists_max_image _ card ne
  obtain ⟨pg, dis⟩ := mem_filter.mp hg
  have gp := mem_powerset.mp pg
  have reich (X) (h : X ∈ G) := (mem_filter.mp (gp h)).2
  let V := G.biUnion id
  have vm : V ⊆ M := by
    intro x hx
    obtain ⟨X, h, hh⟩ := mem_biUnion.mp hx
    exact mem_powerset.mp (mem_filter.mp (gp h)).1 hh
  refine ⟨M \ V, sdiff_subset, ?_, ?_⟩
  · intro X hx
    by_contra! h
    have dx : Disjoint X V := disjoint_left.mpr fun _ x => (mem_sdiff.mp (hx x)).2
    have dg : ∀ Y ∈ G, Disjoint X Y := (disjoint_biUnion_right _ _ _).mp dx
    have absent : X ∉ G := fun h' => (pos X h).ne_empty (disjoint_self.mp (dg X h'))
    have sub : insert X G ⊆ pool := insert_subset
      (mem_filter.mpr ⟨mem_powerset.mpr (hx.trans sdiff_subset), h⟩) gp
    have more := maximal (insert X G) (mem_filter.mpr ⟨mem_powerset.mpr sub, by
      unfold gut
      rw [coe_insert]
      exact Set.PairwiseDisjoint.insert dis (fun Y y _ => dg Y y)⟩)
    rw [card_insert_of_notMem absent] at more
    omega
  · have size : V.card = ∑ X ∈ G, X.card := card_biUnion (t := id) dis
    have gm : G.card ≤ V.card := by
      rw [size]
      simpa using sum_le_sum (s := G) fun X hx => show 1 ≤ X.card from card_pos.mpr (pos X (reich X hx))
    have vl := card_le_card vm
    have h := m.paket (j := j) dis (fun X x => pos X (reich X x)) (gm.trans (vl.trans gr))
    have v := m.block (disjoint_empty_right (s := V)) vm (empty_subset _)
    have t := m.verlust mn
    have cost : K * V.card ≤ ∑ X ∈ G, wert c L X := by
      rw [size, mul_sum]
      exact sum_le_sum fun X hx => (reich X hx).le.trans (Nat.le_add_right _ _)
    have le := Nat.mul_le_mul_left (5*j) vl
    rw [card_sdiff_of_subset vm, Nat.sub_sub_self vl, mul_assoc 2, add_mul]
    change 2 * _ ≤ 2 * wert c L V + 5 * j * V.card at h
    unfold wert at v
    unfold wert at h cost
    omega

end Minimal
end ZL
