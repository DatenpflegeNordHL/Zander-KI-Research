/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Account

/-! A paid step at price 5/2. Twelve points suffice. -/
open Finset Reduction
namespace Gross.Halb
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n}
    {F A : Finset (Fin k)} {P : ℕ}

/-- Only the levels before the last possible cut have to be homogeneous. -/
def BisElf (c : Cube n → Fin k) (X W : Cube n) : Prop :=
  ∀ I J, I ⊆ W → J ⊆ W → I.card = J.card → J.card ≤ 11 → c (X ∪ I) = c (X ∪ J)

/-- The test covers the color of every level that is actually reached. For r = 0 the credit suffices
even with the full surcharge. -/
theorem durchlauf (free : ¬ Diamond c) (dis : Disjoint X W) (lang : 12 ≤ W.card)
    (reihe : BisElf c X W) (r : ℕ) {t p : ℕ} {F A : Finset (Fin k)} {l : List Marke}
    (pos : 0 < t) (ende : t+r = 12)
    (h : Konto c X W P t p F A l) (ok : pruefe r t p l = true) :
    Zahlung c X W P := by
  obtain ⟨T, sub, ct⟩ := exists_subset_card_eq (show t ≤ W.card by omega)
  have klein : t ≤ 12 := by omega
  by_cases geld : 2*t + (if c (X ∪ T) ∈ A then 4 else 0) ≤ p + ertrag t l
  · exact h.schnitt dis pos klein sub ct geld
  have knapp : ¬ 2*t+4 ≤ p + ertrag t l := by
    intro genug
    apply geld
    split <;> omega
  cases r with
  | zero =>
    rw [pruefe] at ok
    exact (knapp (of_decide_eq_true ok)).elim
  | succ r =>
    simp only [pruefe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨neu, alt⟩, nochmal⟩ := ok.resolve_left knapp
    have hit : Rang c X W (c (X ∪ T)) t :=
      fun I hi ci => reihe I T hi sub (ci.trans ct.symm) (by omega)
    rcases mem_union.mp (h.alle (X ∪ T) subset_union_left) with hf | ha
    · have na := disjoint_left.mp h.fremd hf
      rw [ite_eq_right na, Nat.add_zero] at geld
      exact durchlauf free dis lang reihe r (by omega) (by omega) (h.neu hit hf)
        (neu.resolve_left geld)
    · obtain ⟨l', buch, bestanden⟩ :=
        h.buch.alt free dis pos klein sub ct hit ha (pruefe r (t+1) p) alt nochmal
      exact durchlauf free dis lang reihe r (by omega) (by omega)
        ⟨h.fremd, h.alle, buch, h.summe⟩ bestanden
termination_by r

/-- Stronger form. The payment concerns at most twelve new points, and with at least twelve points
only the levels up to eleven have to be homogeneous. -/
theorem zwoelf (free : ¬ Diamond c) (stand : Stand c X F A) (dis : Disjoint X W)
    (lang : 12 ≤ W.card) (reihe : BisElf c X W) : Zahlung c X W (preis5 c X F A) := by
  have hit : Rang c X W (c X) 0 := by
    intro I _ hI
    rw [card_eq_zero.mp hI, union_empty]
  have h := start (W := W) stand
  rcases mem_union.mp (stand.alle X Subset.rfl) with hf | ha
  · rw [ite_eq_right (disjoint_left.mp stand.fremd hf)] at h
    exact durchlauf free dis lang reihe 11 (by decide) (by decide) (h.neu hit hf) test_neu
  · rw [ite_eq_left ha] at h
    have rest : Buch c X W 1 (A.erase (c X)) [] := by
      refine .leer fun b hb I _ _ => ?_
      obtain ⟨Z, hz, col⟩ := stand.zeuge b (mem_erase.mp hb).2
      exact ⟨Z, hz.1.trans subset_union_left, col⟩
    have buch := Buch.dazu (notMem_erase (c X) A) (show 0 < 1 by decide)
      hit.basis sperre_dreizehn rest
    rw [insert_erase ha] at buch
    exact durchlauf free dis lang reihe 11 (by decide) (by decide)
      ⟨h.fremd, h.alle, buch, h.summe⟩ test_alt

end Gross.Halb

namespace Gross

theorem schrittHalb : SchrittHalb := by
  intro n k c X W F A free stand dis lang reihe
  obtain ⟨T, sub, pos, _, F', A', st, geld⟩ :=
    Halb.zwoelf free stand dis (by omega) (fun I J hi hj eq _ => reihe I J hi hj eq)
  have size := card_union_of_disjoint (disjoint_of_subset_right sub dis)
  exact ⟨X ∪ T, F', A', Halb.echt subset_union_left (by omega),
    union_subset_union_right sub, st, by omega⟩

end Gross
