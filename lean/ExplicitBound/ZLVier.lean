/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLDrei

open Finset
open scoped BigOperators
namespace ZL
variable {B d k r : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {W T : Finset (Fin d)} {b : Fin k}

theorem Minimal.rein (m : Minimal B c P L) (size : T.card = 4)
    (col : ∀ e ∈ T.powersetCard 2, c e = b) :
    (tot c L T).card = 1 ∧ b ∈ tot c L T ∧ c T ∈ L ∧ c T ≠ b := by
  obtain ⟨e, he⟩ := powersetCard_nonempty.mpr (by omega : 2 ≤ T.card)
  have anchor := m.paar (mem_powersetCard.mp he).2
  rw [col _ he] at anchor
  have bt : b ∈ tot c L T := by
    apply m.sperre anchor (T.powersetCard 2)
    · rw [card_powersetCard, size]
      decide
    · exact fun E h => ⟨col E h,(mem_powersetCard.mp h).1⟩
    · exact fun E e F f ef => eq_of_subset_of_card_le ef
        ((mem_powersetCard.mp f).2.le.trans (mem_powersetCard.mp e).2.ge)
  have ne := card_pos.mp (by omega : 0 < T.card)
  have := m.verlust ne
  have := card_pos.mpr (show (tot c L T).Nonempty from ⟨b,bt⟩)
  exact ⟨by omega, bt, m.gesaettigt ne (by omega), (mem_tot.mp bt).2 _ (Subset.refl _)⟩

theorem fremdmittel (c : Finset (Fin d) → Fin k) (H : Finset (Fin k))
    (ir : 2 ≤ r) (rw' : r ≤ W.card) :
    (𝔼 T ∈ W.powersetCard r, ((auf (fremd c H W) T).card : ℚ)) =
      (r.choose 2 : ℚ) * dicht (fremd c H W) W.card := by
  rw [paarmittel (E := fremd c H W) (filter_subset _ _) ir rw']
  unfold dicht anteil
  ring

theorem Minimal.erster (m : Minimal B c P L) : Anteil 600 c L 1 36000000000 (91/2000) := by
  intro H u V h1 vn _ arm
  obtain ⟨b, rfl⟩ := card_eq_one.mp h1
  have a : Rahmen B c P L ∅ V Tafel.null := by
    refine ⟨m, ?_, by simp, rfl, vn, by decide, Tafel.nullOk.1⟩
    rw [empty_union]
    exact fun X hx => arm X (hx.trans subset_union_right)
  have sat := a.satt (le_refl 4) (by decide)
  have ss : (𝔼 T ∈ V.powersetCard 4, voll c L ∅ T) ≤ (727000:ℚ) / 1000000 :=
    sat.trans (div_le_div_of_nonneg_right (by exact_mod_cast Tafel.nullOk.2) (by norm_num))
  have ineq (T) (ht : T ∈ V.powersetCard 4) :
      1 ≤ voll c L ∅ T + ((auf (fremd c {b} V) T).card : ℚ) := by
    obtain ⟨tv, size⟩ := mem_powersetCard.mp ht
    by_cases ne : (auf (fremd c {b} V) T).Nonempty
    · exact le_add_of_nonneg_of_le (by unfold voll; split <;> norm_num)
        (by exact_mod_cast card_pos.mpr ne)
    have col (e) (he : e ∈ T.powersetCard 2) : c e = b := by
      by_contra h
      obtain ⟨et, ee⟩ := mem_powersetCard.mp he
      exact ne ⟨e, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨et.trans tv,ee⟩, fun hit => h (mem_singleton.mp hit)⟩, et⟩⟩
    have eq := (m.rein size col).1
    simp [voll, eq, size]
  have rv : 4 ≤ V.card := by omega
  have cost := le_expect (powersetCard_nonempty.mpr rv) ineq
  rw [expect_add_distrib, fremdmittel _ _ (by decide) rv, vn,
    show Nat.choose 4 2 = 6 by decide] at cost
  push_cast at cost
  linarith only [cost,ss]

end ZL
