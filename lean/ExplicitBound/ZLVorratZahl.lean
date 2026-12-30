/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLAuslicht
import ExplicitBound.ZLLokalH
import ExplicitBound.ZLVorrat

open Finset Kern
namespace ZL.Minimal
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {M : Finset (Fin d)} (m : Minimal 999430 c P L)
include m

theorem halb_all (X : Finset (Fin d)) : ((tot c L X).card:ℚ) ≤ 1/2 * X.card + 0 := by
  by_cases ne : X.Nonempty
  · linarith only [m.halb_q ne, Nat.cast_nonneg (α := ℚ) (preisFrueh c L X).card]
  · have := m.untergrenze
    let x : Fin d := ⟨0,by omega⟩
    have h := m.verlust (singleton_nonempty x)
    have l := card_le_card (tot_mono (c := c) (L := L)
      (show X ⊆ {x} by rw [not_nonempty_iff_eq_empty.mp ne]; exact empty_subset _))
    rw [card_singleton] at h
    rw [show (tot c L X).card = 0 by omega]
    simp

theorem grob_arm (md : M.card ≤ 72000000) :
    ∃ U ⊆ M, Karg 65 c L U ∧ 93 * M.card ≤ 93 * U.card + 4 * wert c L M := by
  obtain ⟨U,um,ku,h⟩ := m.auslicht 65 (j := 23) (by decide)
    (M := M) (by omega) (by norm_num) (by norm_num) (fun X _ => m.halb_all X)
  refine ⟨U,um,ku,?_⟩
  have hh : 93 * (M.card:ℚ) ≤ 93 * (U.card:ℚ) + 4 * (wert c L M:ℚ) := by
    push_cast at h
    linarith only [h]
  exact_mod_cast hh

theorem vorrat_zahl :
    (∃ U, Karg 65 c L U ∧ 35000000 ≤ U.card) ∨ (∃ U, Karg 32 c L U ∧ 4997078 ≤ U.card) := by
  have un := m.untergrenze
  by_cases big : 72000000 ≤ d
  · obtain ⟨M, me, mw⟩ := m.start (by decide) big
    obtain ⟨U, _, ku, le⟩ := m.grob_arm me.le
    have hv := m.verlust (card_pos.mp (show 0 < M.card by omega))
    unfold wert at le
    exact Or.inl ⟨U,ku,by omega⟩
  let W : Finset (Fin d) := univ
  have wd : W.card = d := by simp [W]
  obtain ⟨U, uw, ku, le⟩ := m.grob_arm (M := W) (by omega)
  have ws := m.wert_le W
  by_cases hi : 37748736 ≤ d
  · exact Or.inl ⟨U,ku,by omega⟩
  have uc := card_le_card uw
  obtain ⟨V,_,kv,h⟩ := m.auslicht 32 (j := 21) (by decide) (M := U)
    (by omega) (by norm_num) (by norm_num) (fun X xu => m.lokal_h (fun xx => ku X xu (by omega)))
  have hh : 1387 * (U.card:ℚ) ≤ 1387 * (V.card:ℚ) + 900 * (wert c L U:ℚ) := by
    push_cast at h
    linarith only [h]
  have h' : 1387 * U.card ≤ 1387 * V.card + 900 * wert c L U := by exact_mod_cast hh
  have us := m.wert_le U
  exact Or.inr ⟨V,kv,by omega⟩

end ZL.Minimal
