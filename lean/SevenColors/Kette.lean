/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Antichain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform maximal chains in the subsets of `Fin d`.  A colour enters only through
its family `M` of hits, so nothing here depends on the number of colours. -/

open Finset
namespace Kern
variable {d : ℕ}

def band (a b : Finset (Fin d)) (k : ℕ) : Finset (Finset (Fin d)) :=
  (powersetCard k b).filter (a ⊆ ·)

@[simp] theorem mem_band {a b x : Finset (Fin d)} {k : ℕ} :
    x ∈ band a b k ↔ a ⊆ x ∧ x ⊆ b ∧ x.card = k := by
  simp only [band, mem_filter, mem_powersetCard]
  tauto

/-- The first `i` points of the order `p`. -/
def cut (p : Equiv.Perm (Fin d)) (i : ℕ) : Finset (Fin d) := univ.filter (fun x => (p x).val < i)

def Stable (A : Finset (Equiv.Perm (Fin d))) (i j : ℕ) : Prop :=
  ∀ p ∈ A, ∀ q : Equiv.Perm (Fin d), (∀ k : ℕ, k ≤ i ∨ j ≤ k → cut p k = cut q k) → q ∈ A

/-- Number of orders in `A` whose chain meets `M` on rank `k`. -/
def freq (A : Finset (Equiv.Perm (Fin d))) (M : Finset (Finset (Fin d))) (k : ℕ) : ℕ :=
  (A.filter (fun p => cut p k ∈ M)).card

theorem card_band {a b : Finset (Fin d)} {k : ℕ} (h : a ⊆ b) (ha : a.card ≤ k) :
    (band a b k).card = (b.card - a.card).choose (k - a.card) := by
  rw [← card_sdiff_of_subset h, ← card_powersetCard]
  refine card_bij' (fun x _ => x \ a) (fun u _ => a ∪ u) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨ax, xb, xk⟩ := mem_band.mp hx
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff xb (Subset.refl _), by
      rw [card_sdiff_of_subset ax, xk]⟩
  · intro u hu
    obtain ⟨ub, uk⟩ := mem_powersetCard.mp hu
    have dis : Disjoint a u := disjoint_sdiff.mono_right ub
    exact mem_band.mpr ⟨subset_union_left, union_subset h (ub.trans sdiff_subset), by
      rw [card_union_of_disjoint dis, uk]; omega⟩
  · exact fun _ hx => union_sdiff_of_subset (mem_band.mp hx).1
  · exact fun _ hu => union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powersetCard.mp hu).1)

theorem count_swap {α β : Type} (A : Finset α) (B : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] :
    (∑ a ∈ A, (B.filter (p a)).card) = ∑ b ∈ B, (A.filter (fun a => p a b)).card := by
  have aux {γ : Type} (s : Finset γ) (q : γ → Prop) [DecidablePred q] :
      (s.filter q).card = ∑ x ∈ s, if q x then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [aux]
  rw [sum_comm]

theorem mem_cut {p : Equiv.Perm (Fin d)} {i : ℕ} {a : Fin d} : a ∈ cut p i ↔ (p a).val < i := by
  simp [cut]

theorem cut_zero (p : Equiv.Perm (Fin d)) : cut p 0 = ∅ := by ext a; simp [mem_cut]
theorem cut_top (p : Equiv.Perm (Fin d)) : cut p d = univ := by ext a; simp [mem_cut]

theorem cut_size (p : Equiv.Perm (Fin d)) (i : ℕ) (h : i ≤ d) : (cut p i).card = i := by
  refine Eq.trans ?_ (card_range i)
  refine card_bij' (fun a _ => (p a).val)
    (fun n hn => p.symm ⟨n, (mem_range.mp hn).trans_le h⟩) ?_ ?_ ?_ ?_
  · exact fun _ ha => mem_range.mpr (mem_cut.mp ha)
  · intro n hn
    rw [mem_cut, p.apply_symm_apply]
    exact mem_range.mp hn
  · intro a _
    exact p.symm_apply_apply a
  · intro n _
    rw [p.apply_symm_apply]

theorem cut_mono (p : Equiv.Perm (Fin d)) {i j : ℕ} (h : i ≤ j) : cut p i ⊆ cut p j :=
  fun _ ha => mem_cut.mpr ((mem_cut.mp ha).trans_le h)

/-- An involution exchanging the two differences and fixing all other points. -/
private theorem swap_diff {X Y : Finset (Fin d)} (h : X.card = Y.card) :
    ∃ e : Equiv.Perm (Fin d), Function.Involutive e ∧ (∀ a, e a ∈ X ↔ a ∈ Y) ∧
      ∀ a, (a ∈ X ↔ a ∈ Y) → e a = a := by
  let r := equivOfCardEq (card_sdiff_comm h)
  let f (a : Fin d) : Fin d :=
    if hx : a ∈ X \ Y then (r ⟨a, hx⟩).val
    else if hy : a ∈ Y \ X then (r.symm ⟨a, hy⟩).val
    else a
  have left (a : ↥(X \ Y)) : f a = (r a).val := by
    simp only [f, dite_eq_left a.property]
  have right (a : ↥(Y \ X)) : f a = (r.symm a).val := by
    have na : a.val ∉ X \ Y := fun ha =>
      (mem_sdiff.mp ha).2 (mem_sdiff.mp a.property).1
    simp only [f, dite_eq_right na, dite_eq_left a.property]
  have fix (a : Fin d) (ha : a ∈ X ↔ a ∈ Y) : f a = a := by
    have nx : a ∉ X \ Y := fun b => (mem_sdiff.mp b).2 (ha.mp (mem_sdiff.mp b).1)
    have ny : a ∉ Y \ X := fun b => (mem_sdiff.mp b).2 (ha.mpr (mem_sdiff.mp b).1)
    simp only [f, dite_eq_right nx, dite_eq_right ny]
  have eq (a : Fin d) (hx : a ∉ X \ Y) (hy : a ∉ Y \ X) : a ∈ X ↔ a ∈ Y := by
    simp only [mem_sdiff] at hx hy
    tauto
  have inv : Function.Involutive f := by
    intro a
    by_cases hx : a ∈ X \ Y
    · rw [left ⟨a, hx⟩, right, r.symm_apply_apply]
    by_cases hy : a ∈ Y \ X
    · rw [right ⟨a, hy⟩, left, r.apply_symm_apply]
    rw [fix a (eq a hx hy), fix a (eq a hx hy)]
  refine ⟨inv.toPerm f, inv, ?_, fix⟩
  intro a
  change f a ∈ X ↔ a ∈ Y
  by_cases hx : a ∈ X \ Y
  · rw [left ⟨a, hx⟩]
    exact iff_of_false (mem_sdiff.mp (r ⟨a, hx⟩).property).2 (mem_sdiff.mp hx).2
  by_cases hy : a ∈ Y \ X
  · rw [right ⟨a, hy⟩]
    exact iff_of_true (mem_sdiff.mp (r.symm ⟨a, hy⟩).property).1 (mem_sdiff.mp hy).1
  rw [fix a (eq a hx hy)]
  exact eq a hx hy

private def fiber (A : Finset (Equiv.Perm (Fin d))) (i j k : ℕ) (X Y : Finset (Fin d)) :=
  (A.filter (fun p => Y ∈ band (cut p i) (cut p j) k)).filter (fun p => cut p k = X)

private theorem fiber_le {A : Finset (Equiv.Perm (Fin d))} {i j k : ℕ} (lo : i ≤ k) (up : k ≤ j)
    (hs : Stable A i j) {X Y : Finset (Fin d)} (h : X.card = Y.card) :
    (fiber A i j k X Y).card ≤ (fiber A i j k Y X).card := by
  obtain ⟨e, inv, swap, fix⟩ := swap_diff h
  have same (P : Fin d → Prop) (hfix : ∀ a, P a → e a = a) (a : Fin d) : P a ↔ P (e a) := by
    constructor
    · intro ha
      rwa [hfix a ha]
    · intro ha
      rwa [← inv a, hfix (e a) ha]
  apply card_le_card_of_injOn (fun p => e.trans p)
  · intro p hp
    obtain ⟨hp, hx⟩ := mem_filter.mp hp
    obtain ⟨hp, hy⟩ := mem_filter.mp hp
    obtain ⟨iy, yj, yk⟩ := mem_band.mp hy
    have ix : cut p i ⊆ X := hx ▸ cut_mono p lo
    have xj : X ⊆ cut p j := hx ▸ cut_mono p up
    have mem (a : Fin d) (l : ℕ) : a ∈ cut (e.trans p) l ↔ e a ∈ cut p l := by
      rw [mem_cut, mem_cut]
      rfl
    have outside (l) (hl : l ≤ i ∨ j ≤ l) : cut p l = cut (e.trans p) l := by
      ext a
      rw [mem]
      rcases hl with hl | hl
      · apply same (fun a => a ∈ cut p l) _ a
        intro b hb
        have bi := cut_mono p hl hb
        exact fix b (iff_of_true (ix bi) (iy bi))
      · apply not_iff_not.mp
        apply same (fun a => a ∉ cut p l) _ a
        intro b hb
        have bj : b ∉ cut p j := fun b' => hb (cut_mono p hl b')
        exact fix b (iff_of_false (fun bx => bj (xj bx)) (fun by' => bj (yj by')))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hs p hp _ outside, ?_⟩, ?_⟩
    · rw [← outside i (.inl le_rfl), ← outside j (.inr le_rfl)]
      exact mem_band.mpr ⟨ix, xj, h.trans yk⟩
    · ext a
      rw [mem, hx]
      exact swap a
  · intro p _ q _ he
    apply Equiv.ext
    intro a
    have hh := DFunLike.congr_fun he (e.symm a)
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using hh

private abbrev rank (d k : ℕ) := powersetCard k (univ : Finset (Fin d))

private theorem cut_rank (p : Equiv.Perm (Fin d)) {k : ℕ} (hk : k ≤ d) : cut p k ∈ rank d k :=
  mem_powersetCard.mpr ⟨subset_univ _, cut_size p k hk⟩

private theorem single_count {A : Finset (Equiv.Perm (Fin d))} {i j k : ℕ}
    (hj : j ≤ d) (lo : i ≤ k) (up : k ≤ j) (hs : Stable A i j)
    {X : Finset (Fin d)} (hx : X.card = k) :
    (j-i).choose (k-i) * (A.filter (fun p => cut p k = X)).card =
      (A.filter (fun p => X ∈ band (cut p i) (cut p j) k)).card := by
  let B := A.filter (fun p => cut p k = X)
  let D (p : Equiv.Perm (Fin d)) := band (cut p i) (cut p j) k
  have size (p : Equiv.Perm (Fin d)) : ((rank d k).filter (fun Y => Y ∈ D p)).card =
      (j-i).choose (k-i) := by
    have eq : (rank d k).filter (fun Y => Y ∈ D p) = D p := by
      ext Y
      rw [mem_filter, and_iff_right_iff_imp]
      exact fun hy => mem_powersetCard.mpr ⟨subset_univ _, (mem_band.mp hy).2.2⟩
    have ci := cut_size p i (lo.trans (up.trans hj))
    rw [eq, card_band (cut_mono p (lo.trans up)) (ci.le.trans lo), ci, cut_size p j hj]
  calc
    _ = ∑ p ∈ B, ((rank d k).filter (fun Y => Y ∈ D p)).card := by
      rw [sum_const_nat (fun p _ => size p), Nat.mul_comm]
    _ = ∑ Y ∈ rank d k, (B.filter (fun p => Y ∈ D p)).card :=
      count_swap B (rank d k) (fun p Y => Y ∈ D p)
    _ = ∑ Y ∈ rank d k, (fiber A i j k Y X).card := by
      apply sum_congr rfl
      intro Y hy
      have hxy := hx.trans (mem_powersetCard.mp hy).2.symm
      have eq : B.filter (fun p => Y ∈ D p) = fiber A i j k X Y := by
        ext p
        simp only [B, D, fiber, mem_filter]
        tauto
      rw [eq]
      exact Nat.le_antisymm (fiber_le lo up hs hxy) (fiber_le lo up hs hxy.symm)
    _ = _ := by
      symm
      exact card_eq_sum_card_fiberwise (f := fun p => cut p k)
        (fun p _ => cut_rank p (up.trans hj))

/-- In a stable set of orders the set on rank `k` is uniform between the cuts `i` and `j`. -/
theorem band_count {A : Finset (Equiv.Perm (Fin d))} {i j k : ℕ} (M : Finset (Finset (Fin d)))
    (hj : j ≤ d) (lo : i ≤ k) (up : k ≤ j) (hs : Stable A i j) :
    (j-i).choose (k-i) * freq A M k =
      ∑ p ∈ A, ((band (cut p i) (cut p j) k).filter (fun X => X ∈ M)).card := by
  let D (p : Equiv.Perm (Fin d)) := band (cut p i) (cut p j) k
  let Z := (rank d k).filter (fun X => X ∈ M)
  have split : freq A M k = ∑ X ∈ Z, (A.filter (fun p => cut p k = X)).card := by
    rw [sum_card_fiberwise_eq_card_filter A Z (fun p => cut p k)]
    unfold freq
    apply congrArg Finset.card
    apply filter_congr
    intro p _
    simp only [Z, mem_filter, cut_rank p (up.trans hj), true_and]
  rw [split, mul_sum]
  calc
    _ = ∑ X ∈ Z, (A.filter (fun p => X ∈ D p)).card := by
      apply sum_congr rfl
      intro X hx
      exact single_count hj lo up hs (mem_powersetCard.mp (mem_filter.mp hx).1).2
    _ = ∑ p ∈ A, (Z.filter (fun X => X ∈ D p)).card :=
      (count_swap A Z (fun p X => X ∈ D p)).symm
    _ = _ := by
      apply sum_congr rfl
      intro p _
      apply congrArg Finset.card
      ext X
      simp only [Z, mem_filter, D]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
        ⟨⟨mem_powersetCard.mpr ⟨subset_univ _, (mem_band.mp h.1).2.2⟩, h.2⟩, h.1⟩⟩

theorem uniform (M : Finset (Finset (Fin d))) {k : ℕ} (hk : k ≤ d) :
    d.choose k * freq univ M k =
      (M.filter (fun X => X.card = k)).card * (univ : Finset (Equiv.Perm (Fin d))).card := by
  have h := band_count (A := univ) (i := 0) (j := d) M le_rfl (Nat.zero_le k) hk
    (fun _ _ _ _ => mem_univ _)
  have eq (p : Equiv.Perm (Fin d)) :
      (band (cut p 0) (cut p d) k).filter (fun X => X ∈ M) = M.filter (fun X => X.card = k) := by
    ext X
    simp [cut_zero, cut_top, and_comm]
  simp only [Nat.sub_zero, eq, sum_const, nsmul_eq_mul, Nat.cast_id] at h
  exact h.trans (Nat.mul_comm _ _)

end Kern
