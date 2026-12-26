/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Ramsey
import FixedGap.Average
import FixedGap.Replace
import FixedGap.EightPoints
import FixedGap.Descent

/-! The theorem with a fixed gap to 4k, without open assumptions. -/

open Finset Reduction Stack
namespace Abstand

/-- Extremal colorings have bounded dimension, independently of the number of colors. -/
theorem beschraenkt : ∃ B, ∀ r k (c : Cube r → Fin k), Extremal c → r < B := by
  obtain ⟨M, pos, hM⟩ := schluss homogen
  obtain ⟨B, hB⟩ := auswahl M pos
  refine ⟨B, fun r k c E => ?_⟩
  by_contra big
  exact hM r k c E (hB r (not_lt.mp big) k c (mittel E))

/-- From dimension 4k + B on, every coloring with k colors contains a monochromatic D₆. -/
theorem erzwungen : ∃ B, ∀ k n, 4 * k + B ≤ n → ∀ c : Cube n → Fin k, Raute 6 c :=
  obergrenze beschraenkt

/-- With one number B for all k ≥ 1 we have 4k ≤ Rₖ(D₅) ≤ Rₖ(D₆) ≤ 4k + B. -/
theorem festerAbstand :
    ∃ B, ∀ k, 1 ≤ k → 4 * k ≤ R 5 k ∧ R 5 k ≤ R 6 k ∧ R 6 k ≤ 4 * k + B :=
  abstand_aus beschraenkt

theorem grenzwert_fuenf :
    Filter.Tendsto (fun k => (R 5 k : ℝ) / k) Filter.atTop (nhds 4) := by
  obtain ⟨B, h⟩ := festerAbstand
  exact grenzwert fun k hk => ⟨(h k hk).1, (h k hk).2.1.trans (h k hk).2.2⟩

theorem grenzwert_sechs :
    Filter.Tendsto (fun k => (R 6 k : ℝ) / k) Filter.atTop (nhds 4) := by
  obtain ⟨B, h⟩ := festerAbstand
  exact grenzwert fun k hk => ⟨(h k hk).1.trans (h k hk).2.1, (h k hk).2.2⟩

/-- The least dimension is attained: in dimension Rₖ(D₆) every coloring contains a copy. -/
theorem angenommen (k : ℕ) (c : Cube (R 6 k) → Fin k) : Raute 6 c := by
  obtain ⟨B, h⟩ := erzwungen
  exact Nat.sInf_mem (s := {n | ∀ c : Cube n → Fin k, Raute 6 c}) ⟨4 * k + B, h k _ le_rfl⟩ c

end Abstand
