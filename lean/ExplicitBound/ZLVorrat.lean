/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLArm
import ExplicitBound.ZLAbfall

open Finset
open scoped BigOperators
namespace ZL.Minimal
variable {B d k r : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}

theorem start (m : Minimal B c P L) (ir : 2 ≤ r) (rd : r ≤ d) :
    ∃ M : Finset (Fin d), M.card = r ∧ masse c L M ≤ 5 * M.card := by
  let W : Finset (Fin d) := univ
  have wd : W.card = d := by simp [W]
  have rw' := rd.trans wd.ge
  let f (T : Finset (Fin d)) (b : Fin k) : ℚ := beste c T b
  have a : Abzug W L (tot c L) r f (paargewicht r) := by
    refine ⟨fun _ => sdiff_subset, fun _ sub _ => tot_mono sub,
      fun _ _ _ => by unfold paargewicht; positivity, ?_⟩
    intro X _ rx b hb
    choose F hf ef using (fun T => maximum c T b)
    have h (T) (_ : T ∈ X.powersetCard r) : Wahl c ∅ T 2 (F T) := by
      refine ⟨fun Y hy => ?_, fun Y hy => ?_, fun Y hy Z hz _ => (hf T).anti _ hy _ hz⟩
      · simpa using ((hf T).ort _ hy).2
      · simpa using (hf T).gross _ hy
    have eq (T) : fach c (F T) b = F T :=
      filter_true_of_mem fun Y hy => ((hf T).ort Y hy).1
    have pre := m.schatten (b := b) (S := ∅) (by simpa using hb) ir rx h
    simpa only [eq, ef, f, paargewicht, mul_div_assoc] using pre
  have ht (X) (_ : X ⊆ W) (rx : r ≤ X.card) : 2 * (tot c L X).card ≤ X.card := by
    have := m.verlust (S := X) (card_pos.mp (by omega))
    omega
  have endw : rest L r f W (tot c L W) + paargewicht r W.card * (tot c L W).card ≤
      W.card * paargewicht r W.card + 0 := by
    have le : rest L r f W (tot c L W) ≤ ∑ _b ∈ L \ tot c L W, paargewicht r W.card :=
      sum_le_sum (a.last W (Subset.refl _) rw')
    refine (add_le_add_left le _).trans ?_
    have lp := card_le_card m.ganz.teilL
    have big := m.gross
    have card : (L \ tot c L W).card + (tot c L W).card ≤ W.card := by
      rw [card_sdiff_add_card_eq_card (show tot c L W ⊆ L from sdiff_subset)]
      omega
    rw [add_zero, sum_const, nsmul_eq_mul, mul_comm (paargewicht _ _), ← add_mul, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (a.pos _ rw' le_rfl)
  have avg := a.paare (g := fun T => (masse c L T : ℚ)) ir rw' ht
    (by intro T _; simp [masse, f]) endw
  obtain ⟨M, mem, le⟩ := exists_le_of_expect_le (powersetCard_nonempty.mpr rw') avg
  have eq := (mem_powersetCard.mp mem).2
  refine ⟨M, eq, ?_⟩
  rw [eq]
  rw [add_zero] at le
  exact_mod_cast le

theorem vorrat (m : Minimal (10^12) c P L) :
    ∃ U : Finset (Fin d), Arm 600 c L U ∧ 800000000000 ≤ U.card := by
  have lp := card_le_card m.ganz.teilL
  have big := m.gross
  obtain ⟨M, eq, le⟩ := m.start (r := 10^12) (by decide) (by omega)
  obtain ⟨U, _, arm, num⟩ := m.restarm (j := 40) 600 (card_pos.mp (by omega)) (by omega) le
  exact ⟨U, arm, by omega⟩

end ZL.Minimal
