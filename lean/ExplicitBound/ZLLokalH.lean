/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRand

open Finset Kern
open scoped BigOperators
namespace ZL
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {W : Finset (Fin d)}

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem lokal_deckt (W : Finset (Fin d)) :
    (W.card:ℚ) - 18 ≤ 5 * (preisFrueh c L W).card +
      (gang W (zaehlt c (L \ tot c L W)) + 21/20 * (tot c L W).card) := by
  let R := W.powerset.image c ∪ L
  have deck : ∀ X ⊆ W, c X ∈ R := fun X h =>
    mem_union_left _ (mem_image_of_mem c (mem_powerset.mpr h))
  have eq : R \ L = preisFrueh c L W := by
    exact union_sdiff_right _ _
  have g := gang_deckt deck
  rw [gang_zerlegt W c R L subset_union_right, eq, gang_zerlegt W c L (tot c L W) sdiff_subset] at g
  exact g.trans (add_le_add (m.freie _ _) (add_le_add le_rfl (m.alte _ sdiff_subset)))

theorem halb_q (ne : W.Nonempty) :
    2 * ((tot c L W).card + ((preisFrueh c L W).card:ℚ)) + 1 ≤ W.card := by
  have h := m.verlust ne
  exact_mod_cast (show 2*((tot c L W).card+(preisFrueh c L W).card)+1 ≤ W.card by omega)

theorem lokal_h (arm : 46 ≤ W.card → masse c L W ≤ 65 * W.card) :
    ((tot c L W).card:ℚ) ≤ 19/50 * W.card + 5 := by
  by_cases ne : W.Nonempty
  · have eq := m.halb_q ne
    by_cases h : 46 ≤ W.card
    · linarith only [m.lokal_deckt W, randkosten h (arm h), eq, Nat.cast_nonneg (α := ℚ) W.card]
    · have h' : (W.card:ℚ) ≤ 45 := by exact_mod_cast (show W.card ≤ 45 by omega)
      linarith only [h', eq, Nat.cast_nonneg (α := ℚ) (preisFrueh c L W).card]
  · have zero : tot c L W = ∅ := by
      by_cases nd : 0 < d
      · let x : Fin d := ⟨0,nd⟩
        have h := m.verlust (singleton_nonempty x)
        have l := card_le_card (tot_mono (c := c) (L := L)
          (show W ⊆ {x} by rw [not_nonempty_iff_eq_empty.mp ne]; exact empty_subset _))
        rw [card_singleton] at h
        exact card_eq_zero.mp (by omega)
      · have := card_le_card m.ganz.teilL
        have := m.gross
        have := card_le_card (show tot c L W ⊆ L from sdiff_subset)
        exact card_eq_zero.mp (by omega)
    rw [zero, card_empty, Nat.cast_zero]
    positivity

end Minimal
end ZL
