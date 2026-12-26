/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.LastRow

/-! The additional exclusion when the two rows agree in the window. Three upper sets with one point
of W more than the bottom and three lower sets with one point of W less than the top form the
forbidden antichain. -/

open Finset Reduction
namespace Gross.B
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {h : Fin n}

private theorem sechs {L Y : Cube n} (free : ¬ Diamond c) (ends : c L = c Y)
    (p q : Fin 3 → Cube n)
    (hp : ∀ i, c (p i) = c L ∧ L ⊂ p i ∧ p i ⊂ Y)
    (hq : ∀ i, c (q i) = c L ∧ L ⊂ q i ∧ q i ⊂ Y)
    (ap : ∀ i j, p i ⊆ p j → i = j) (aq : ∀ i j, q i ⊆ q j → i = j)
    (pq : ∀ i j, ¬ p i ⊆ q j) (qp : ∀ i j, ¬ q i ⊆ p j) : False := by
  have sp (i : Fin (3+3)) :
      c (Fin.append p q i) = c L ∧ L ⊂ Fin.append p q i ∧ Fin.append p q i ⊂ Y := by
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hp i
    | right i => simpa only [Fin.append_right] using hq i
  refine free ⟨L, Y, Fin.append p q, ends, fun i => (sp i).1, fun i => (sp i).2, ?_⟩
  change ∀ i j : Fin (3+3), i ≠ j → ¬ Fin.append p q i ⊆ Fin.append p q j
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right] <;> intro ne sub
  · exact ne (congrArg _ (ap _ _ sub))
  · exact pq _ _ sub
  · exact qp _ _ sub
  · exact ne (congrArg _ (aq _ _ sub))

private theorem anti {p : Fin 3 → Cube n} {m : ℕ}
    (dw : Disjoint X W) (inj : Function.Injective p)
    (pw : ∀ i, p i ⊆ W) (sz : ∀ i, (p i).card = m) (i j : Fin 3)
    (sub : X ∪ p i ⊆ X ∪ p j) : i = j :=
  inj (eq_of_subset_of_card_le (anteil dw (pw i) sub) (by rw [sz i, sz j]))

theorem kreuz {a l : ℕ} {b : Fin k} (free : ¬ Diamond c) (dw : Disjoint X W)
    (hx : h ∉ X) (hw : h ∉ W) (u : Reihe c X W) (v : Reihe c (insert h X) W)
    (al : a+3 ≤ l) (lm : l ≤ W.card)
    (c0 : farbe c X W a = b) (c1 : farbe c (insert h X) W (a+1) = b)
    (c2 : farbe c X W (l-1) = b) (c3 : farbe c (insert h X) W l = b) : False := by
  have dh := disjoint_insert_left.mpr ⟨hw, dw⟩
  obtain ⟨T, tw, ct⟩ := exists_subset_card_eq lm
  obtain ⟨I, it, ci⟩ := exists_subset_card_eq (show a ≤ T.card by omega)
  obtain ⟨p, ip, sp⟩ := varianten (i := a+1) (d := 3) it ci ct (by omega) (by omega)
    (by rw [show a+1-a = 1 by omega, Nat.choose_one_right]; omega)
  obtain ⟨q, iq, sq⟩ := varianten (i := l-1) (d := 3) it ci ct (by omega) (by omega)
    (by rw [show l-1-a = l-a-1 by omega, Nat.choose_symm (by omega), Nat.choose_one_right]; omega)
  have pw (i) := (sp i).2.1.1.trans tw
  have qw (i) := (sq i).2.1.1.trans tw
  have lo := (rang u (it.trans tw) ci).trans c0
  have hi := (rang v tw ct).trans c3
  apply sechs free (lo.trans hi.symm) (fun i => insert h X ∪ p i) (fun i => X ∪ q i)
  · intro i
    exact ⟨(rang v (pw i) (sp i).2.2).trans (c1.trans lo.symm),
      (echt dw (pw i) (sp i).1).trans_subset
        (union_subset_union (subset_insert _ _) (Subset.refl _)),
      echt dh tw (sp i).2.1⟩
  · intro i
    exact ⟨(rang u (qw i) (sq i).2.2).trans (c2.trans lo.symm),
      echt dw (qw i) (sq i).1,
      (echt dw tw (sq i).2.1).trans_subset
        (union_subset_union (subset_insert _ _) (Subset.refl _))⟩
  · exact anti dh ip pw (fun i => (sp i).2.2)
  · exact anti dw iq qw (fun i => (sq i).2.2)
  · intro i j sub
    exact hw (qw j ((mem_union.mp (sub (mem_union_left _ (mem_insert_self _ _)))).resolve_left hx))
  · intro i j sub
    have le := card_le_card (anteil dh (qw i) sub)
    rw [(sq i).2.2, (sp j).2.2] at le
    omega

end Gross.B
