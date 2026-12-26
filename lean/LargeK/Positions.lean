/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.NewColors

/-! Positions start at zero. To compare at position j we take j points on the far left and the other
fixed points on the far right. -/

open Finset Reduction
namespace Gross
variable {n : ℕ} {S T U : Cube n} {x y : Fin n}

def stelle (U : Cube n) (x : Fin n) : ℕ := (U.filter (· < x)).card

theorem stelle_lt (hx : x ∈ U) : stelle U x < U.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun rev => lt_irrefl x (mem_filter.mp (rev hx)).2⟩

theorem stelle_strikt (hx : x ∈ U) (lt : x < y) : stelle U x < stelle U y := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨inU, low⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨inU, low.trans lt⟩
  · intro rev
    exact lt_irrefl x (mem_filter.mp (rev (mem_filter.mpr ⟨hx, lt⟩))).2

theorem stelle_inj (U : Cube n) : Set.InjOn (stelle U) ↑U := by
  intro a ha b hb eq
  rcases lt_trichotomy a b with h | h | h
  · exact ((stelle_strikt ha h).ne eq).elim
  · exact h
  · exact ((stelle_strikt hb h).ne eq.symm).elim

theorem stelle_alle {j : ℕ} (hj : j < U.card) : ∃ a ∈ U, stelle U a = j := by
  have all : U.image (stelle U) = range U.card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro l hl
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
      exact mem_range.mpr (stelle_lt ha)
    · rw [card_range, card_image_of_injOn (stelle_inj U)]
  exact mem_image.mp (all.symm ▸ mem_range.mpr hj : j ∈ U.image (stelle U))

theorem stelle_vor (hx : x ∉ T) (lt : x < y) :
    stelle (insert x T) y = stelle T y + 1 := by
  unfold stelle
  rw [filter_insert, ite_eq_left lt, card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]

theorem stelle_nach (le : y ≤ x) : stelle (insert x T) y = stelle T y := by
  unfold stelle
  rw [filter_insert, ite_eq_right (not_lt.mpr le)]

/-- All points outside T are inserted at the same position. -/
theorem festeRaender (S : Cube n) (d j : ℕ) (size : d ≤ S.card) (hj : j ≤ d) :
    ∃ T ⊆ S, T.card = d ∧ ∀ x ∈ S \ T, stelle T x = j := by
  induction d generalizing S j with
  | zero =>
    refine ⟨∅, empty_subset _, rfl, fun x _ => ?_⟩
    simp [stelle, show j = 0 by omega]
  | succ d ih =>
    have ne : S.Nonempty := card_pos.mp (by omega)
    cases j with
    | zero =>
      let a := S.max' ne
      have ha : a ∈ S := max'_mem _ _
      obtain ⟨T, ts, ct, pos⟩ := ih (S.erase a) 0
        (by rw [card_erase_of_mem ha]; omega) (by omega)
      have nt : a ∉ T := fun h => notMem_erase a S (ts h)
      refine ⟨insert a T, insert_subset ha (ts.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem nt, ct], ?_⟩
      intro x hx
      obtain ⟨hs, out⟩ := mem_sdiff.mp hx
      have nx : x ≠ a := fun e => out (mem_insert.mpr (Or.inl e))
      rw [stelle_nach (show x ≤ a from le_max' S x hs)]
      exact pos x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨nx, hs⟩, fun h => out (mem_insert_of_mem h)⟩)
    | succ j =>
      let a := S.min' ne
      have ha : a ∈ S := min'_mem _ _
      obtain ⟨T, ts, ct, pos⟩ := ih (S.erase a) j
        (by rw [card_erase_of_mem ha]; omega) (by omega)
      have nt : a ∉ T := fun h => notMem_erase a S (ts h)
      refine ⟨insert a T, insert_subset ha (ts.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem nt, ct], ?_⟩
      intro x hx
      obtain ⟨hs, out⟩ := mem_sdiff.mp hx
      have nx : x ≠ a := fun e => out (mem_insert.mpr (Or.inl e))
      have lt : a < x := lt_of_le_of_ne (min'_le S x hs) nx.symm
      rw [stelle_vor nt lt, pos x (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨nx, hs⟩, fun h => out (mem_insert_of_mem h)⟩)]

end Gross
