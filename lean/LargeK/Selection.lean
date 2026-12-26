/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Comparisons
import FixedGap.Ramsey

/-! Selection, thinning out from the top level down. For level i the coloring for Ramsey's theorem
consists of two sequences of i truth values. -/

open Finset Reduction
namespace Gross

theorem auslese : Auslese := by
  intro r b large
  change ∃ L, AuswahlAb r b L
  induction r with
  | zero =>
    refine ⟨b, fun n β g₁ g₂ V hv => ?_⟩
    obtain ⟨S, sv, cs⟩ := exists_subset_card_eq hv
    exact ⟨S, sv, cs, fun _ _ i lo hi => by omega⟩
  | succ r ih =>
    obtain ⟨M, smaller⟩ := ih (by omega)
    let Bits := Fin (r+1) → Prop
    let enc := Fintype.equivFin (Bits × Bits)
    obtain ⟨L, ram⟩ := Abstand.ramseyAussage (Fintype.card (Bits × Bits)) (r+1+1) M
    refine ⟨L, fun n β g₁ g₂ V hv => ?_⟩
    let bits (g : Cube n → β) (U : Cube n) : Bits := fun j => vergleich g U j.val
    let code (U : Cube n) := enc (bits g₁ U, bits g₂ U)
    obtain ⟨W, wv, cw, a, mono⟩ := ram (Fin n) V hv code
    obtain ⟨S, sw, cs, test⟩ := smaller n β g₁ g₂ W cw.ge
    refine ⟨S, sw.trans wv, cs, ?_⟩
    intro g hg i lo hi
    by_cases small : i ≤ r
    · exact test g hg i lo small
    have eq : i = r+1 := by omega
    subst i
    apply rangtest_von_vergleichen (by omega)
    intro U us cu T ts ct j hj
    have pairs : (bits g₁ U, bits g₂ U) = (bits g₁ T, bits g₂ T) :=
      enc.injective ((mono U (us.trans sw) cu).trans (mono T (ts.trans sw) ct).symm)
    have same : bits g U = bits g T := by
      rcases hg with h | h
      · rw [h]; exact congrArg Prod.fst pairs
      · rw [h]; exact congrArg Prod.snd pairs
    exact Iff.of_eq (congrFun same ⟨j, hj⟩)

end Gross
