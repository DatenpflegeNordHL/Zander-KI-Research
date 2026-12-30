/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Sieben
import SevenColors.Schluss7

namespace Kern

/-- If three anchors suffice for every `k ≥ 7`, so do two for every `k ≥ 6`. -/
theorem anker2_alle (h : ∀ q, 5 ≤ q → Anker (q+2) 3 (4*q+5)) :
    ∀ q, 4 ≤ q → Anker (q+2) 2 (4*q+7) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro four
    rcases (by omega : q = 4 ∨ 5 ≤ q) with rfl | five
    · exact anker62
    · obtain ⟨r, rfl⟩ : ∃ r, q = r+1 := ⟨q-1, by omega⟩
      exact Anker.zwei four (h _ five) (ih r (by omega) (by omega))
        (voll_bis (r+1) (fun j a b => ih j (by omega) a) (r+1) le_rfl).raute

/-- **The formula under A(k,3) for `k ≥ 7`.** -/
theorem formel (h : ∀ q, 5 ≤ q → Anker (q+2) 3 (4*q+5)) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  have up := (voll_bis k (fun q a _ => anker2_alle h q a) k le_rfl).raute
  exact ⟨kleinste up (by omega) (by omega), kleinste up (by omega) (by omega)⟩

/-- Up to six colours without any hypothesis. -/
theorem bis_sechs (k : ℕ) (le : k ≤ 6) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  have up := (voll_bis 6 (fun q a b => by
    obtain rfl : q = 4 := by omega
    exact anker62) k le).raute
  exact ⟨kleinste up (by omega) (by omega), kleinste up (by omega) (by omega)⟩

/-- **Seven colours under the local exclusion on 25 points.** -/
theorem sieben_bedingt (lokal : Lokal25) :
    IsLeast (dimensionen 7 5) 28 ∧ IsLeast (dimensionen 7 6) 28 :=
  sieben_genau (anker72 lokal) anker62

end Kern
