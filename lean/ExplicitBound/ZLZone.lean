/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRandNeu
import ExplicitBound.ZLProfilSumme
import ExplicitBound.ZLStufen
import ExplicitBound.ZLSchraeg

open Finset
namespace ZL
variable {B d k K : ℕ} {c : Finset (Fin d) → Fin k} {P L H G : Finset (Fin k)}
  {U W X : Finset (Fin d)} {j j' : ℚ} {u : Fin k → Fin d}

structure Zone (K : ℕ) (c : Finset (Fin d) → Fin k) (L H : Finset (Fin k))
    (W : Finset (Fin d)) (j : ℚ) : Prop where
  arm : Karg K c L W
  kh : 18 ≤ K
  haus : ∀ X ⊆ W, ((tot c L X \ H).card:ℚ) ≤ 19/50 * X.card + j

theorem Zone.teil (h : Zone K c L H W j) (xw : X ⊆ W) (hg : H ⊆ G) (jj : j ≤ j') :
    Zone K c L G X j' where
  arm := h.arm.teil xw
  kh := h.kh
  haus := by
    intro T ht
    have le := card_le_card (sdiff_subset_sdiff (Subset.refl (tot c L T)) hg)
    exact (show ((tot c L T \ G).card:ℚ) ≤ (tot c L T \ H).card by exact_mod_cast le).trans
      ((h.haus T (ht.trans xw)).trans (add_le_add le_rfl jj))

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem zone_gross (arm : Karg 65 c L U) : Zone 65 c L ∅ U 5 where
  arm := arm
  kh := by decide
  haus := fun X xu => by
    rw [sdiff_empty]
    exact m.lokal_h fun h => arm X xu (by omega)

theorem zone_klein (arm : Karg 32 c L U) : Zone 32 c L ∅ U (7/2) where
  arm := arm
  kh := by decide
  haus := fun X xu => by
    rw [sdiff_empty]
    exact m.lokal_neu fun h => arm X xu (by omega)

theorem zone_sterne (arm : Karg 32 c L U) (s : Sterne c H u W)
    (hu : H.image u ∪ W ⊆ U) (hj : 7/2 - 31/50 * (H.card:ℚ) ≤ j) (jp : 2 ≤ j) :
    Zone 32 c L H W j where
  arm := arm.teil (subset_union_right.trans hu)
  kh := by decide
  haus := by
    intro X xw
    by_cases h : 6 ≤ X.card
    · let V := H.image u ∪ X
      have vu : V ⊆ U := (union_subset_union (Subset.refl _) xw).trans hu
      have le := m.lokal_neu (W := V) fun a => arm V vu (by omega)
      have tv := m.sterneTot s xw h
      change H ⊆ tot c L V at tv
      have sub : tot c L X \ H ⊆ tot c L V \ H :=
        sdiff_subset_sdiff (tot_mono subset_union_right) (Subset.refl _)
      have num := card_le_card sub
      rw [card_sdiff_of_subset tv] at num
      have lo := card_le_card tv
      have cc : (tot c L X \ H).card + H.card ≤ (tot c L V).card := by
        change H.card ≤ (tot c L V).card at lo
        omega
      have sz : V.card ≤ H.card + X.card := (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
      linarith only [hj,le,show ((tot c L X \ H).card:ℚ) + H.card ≤ (tot c L V).card by exact_mod_cast cc,
        show (V.card:ℚ) ≤ H.card + (X.card:ℚ) by exact_mod_cast sz]
    · have lo : (tot c L X \ H).card ≤ 2 := by
        apply (card_le_card (show tot c L X \ H ⊆ tot c L X from sdiff_subset)).trans
        by_cases ne : X.Nonempty
        · have := m.verlust ne
          omega
        · have emp : X = ∅ := not_nonempty_iff_eq_empty.mp ne
          by_cases nd : 0 < d
          · let x : Fin d := ⟨0,nd⟩
            have hl := m.verlust (singleton_nonempty x)
            have lp := card_le_card (tot_mono (c := c) (L := L)
              (show X ⊆ {x} by rw [emp]; exact empty_subset _))
            rw [card_singleton] at hl
            omega
          · have := card_le_card m.ganz.teilL
            have := m.gross
            have := card_le_card (show tot c L X ⊆ L from sdiff_subset)
            omega
      exact (show ((tot c L X \ H).card:ℚ) ≤ 2 by exact_mod_cast lo).trans
        (jp.trans (le_add_of_nonneg_left (by positivity)))
end Minimal
end ZL
