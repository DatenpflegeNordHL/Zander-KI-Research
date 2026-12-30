/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLEnde
import FixedGap.Proof

theorem eigen (k n : ℕ) (hk : 1 ≤ k) (hn : 4 * k + 999430 ≤ n) (c : Finset (Fin n) → Fin k) :
    ∃ (l u : Finset (Fin n)) (p : Fin 6 → Finset (Fin n)), c l = c u ∧ (∀ i, c (p i) = c l) ∧
      (∀ i, l ⊂ p i ∧ p i ⊂ u) ∧ ∀ i j, i ≠ j → ¬ p i ⊆ p j := by
  have h : Abstand.R 6 k ≤ n := (ZL.stufeDrei k hk).2.trans hn
  let e := Fin.castLEEmb h
  obtain ⟨l, u, p, a, b, s, w⟩ := Abstand.angenommen k (fun X => c (X.map e))
  exact ⟨l.map e, u.map e, fun i => (p i).map e, a, b,
    fun i => ⟨Finset.map_ssubset_map.mpr (s i).1, Finset.map_ssubset_map.mpr (s i).2⟩,
    fun i j ne q => w i j ne (Finset.map_subset_map.mp q)⟩
