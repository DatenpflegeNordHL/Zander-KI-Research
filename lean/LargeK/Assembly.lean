/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Phases

/-! The theorem from its four parts and the bound on the number of old colors. The thresholds do not
depend on the number of colors. -/

open Finset Reduction Stack
namespace Gross

theorem grosseWuerfel (half : SchrittHalb) (two : SchrittZwei)
    (close : Abschluss) (pick : Auslese) :
    ∃ N, ∀ n k, N ≤ n → 4*k ≤ n → ∀ c : Cube n → Fin k, Diamond c := by
  obtain ⟨B, low⟩ := wenige_alte
  obtain ⟨H, pH⟩ : ∃ H, AuswahlAb 2048 (8192 + 2*B) H :=
    pick 2048 _ (by omega)
  let M := 2*B + 241*H
  obtain ⟨L, pL⟩ : ∃ L, AuswahlAb 120 (360 + M) L :=
    pick 120 _ (by omega)
  let Q := L + 360*H + 1
  obtain ⟨N, pN⟩ : ∃ N, AuswahlAb (2*Q) (6*Q) N :=
    pick (2*Q) _ (by unfold Q; omega)
  refine ⟨N, fun n k large enough c => ?_⟩
  by_contra free
  obtain ⟨R, W, wr, stock, last⟩ := reserve close pN free large
  have start : Stand c ∅ univ ∅ :=
    ⟨by simp, fun Y _ => mem_union_left _ (mem_univ _), by simp⟩
  have cost : preis5 c ∅ univ ∅ + 2 * (∅ : Cube n).card ≤ 2*n := by
    simp [preis5]
    omega
  obtain ⟨X, F, A, s, paid, old, keep, out⟩ :=
    erstePhase half pH (fun X F A => low n k c X F A free) free start cost
      (show R ⊆ (∅ : Cube n)ᶜ by simp)
  have unused : W ⊆ W \ X := fun _ h => mem_sdiff.mpr ⟨h, mem_compl.mp (keep (wr h))⟩
  have le := card_le_card unused
  exact zweitePhase two pL free wr last s paid (sdiff_subset.trans keep) H out
    (by unfold Q at stock; omega) (by unfold M; omega)

/-- The exact formula for D₅ and D₆ for all sufficiently large k. -/
theorem gross : SchrittHalb → SchrittZwei → Abschluss → Auslese → Ziel := by
  intro half two close pick
  obtain ⟨N, hN⟩ := grosseWuerfel half two close pick
  obtain ⟨_, bounds⟩ := Abstand.festerAbstand
  refine ⟨N + 1, fun k hk => ?_⟩
  have hit : 4*k ∈ {n | ∀ c : Cube n → Fin k, Abstand.Raute 6 c} :=
    fun c => (Abstand.raute_sechs c).mpr (hN (4*k) k (by omega) le_rfl c)
  have upper : Abstand.R 6 k ≤ 4*k := Nat.sInf_le hit
  obtain ⟨lower, mono, _⟩ := bounds k (by omega)
  exact ⟨le_antisymm (mono.trans upper) lower, le_antisymm upper (lower.trans mono)⟩

end Gross
