/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Spacing

/-! The first two positions are both charged to the color of the first one. Its further hits satisfy
the same bound as those of the old colors. -/
open Finset Reduction
namespace Gross.B
variable {n k : ℕ}

theorem drei {s : Finset ℕ} (h : 3 ≤ s.card) :
    ∃ a ∈ s, ∃ i ∈ s, ∃ b ∈ s, a < i ∧ i < b := by
  obtain ⟨t, sub, h⟩ := exists_subset_card_eq h
  have mem := fun x => sub (orderEmbOfFin_mem t h x)
  exact ⟨_, mem 0, _, mem 1, _, mem 2,
    (t.orderEmbOfFin h).strictMono (by decide), (t.orderEmbOfFin h).strictMono (by decide)⟩

theorem fuenf {s : Finset ℕ} (h : 5 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ i ∈ s, ∃ d ∈ s, ∃ e ∈ s, a < b ∧ b < i ∧ i < d ∧ d < e := by
  obtain ⟨t, sub, h⟩ := exists_subset_card_eq h
  have mem := fun x => sub (orderEmbOfFin_mem t h x)
  have st := (t.orderEmbOfFin h).strictMono
  exact ⟨_, mem 0, _, mem 1, _, mem 2, _, mem 3, _, mem 4,
    st (by decide), st (by decide), st (by decide), st (by decide)⟩

def treffer (w : ℕ → Fin k) (N : ℕ) (b : Fin k) :=
  (Ico 2 N).filter fun i => w i = b

theorem trifft {w : ℕ → Fin k} {N i : ℕ} {b : Fin k} :
    i ∈ treffer w N b ↔ (2 ≤ i ∧ i < N) ∧ w i = b := by
  simp [treffer]

def punkt (z : Fin k) (r : ℕ) (b : Fin k) := if b = z then r else 0
def last (w : ℕ → Fin k) (N : ℕ) (b : Fin k) :=
  (treffer w N b).card + punkt (w 0) 2 b
def grund (F A : Finset (Fin k)) (b : Fin k) :=
  (if b ∈ F then 4 else 0) + (if b ∈ A then 2 else 0)
def wert (F A : Finset (Fin k)) (z b : Fin k) :=
  grund F A b + punkt z (if z ∈ A then 2 else 0) b

theorem sum_punkt (z : Fin k) (r : ℕ) : ∑ b, punkt z r b = r := by
  simp [punkt]

theorem sum_last (w : ℕ → Fin k) (N : ℕ) : N ≤ ∑ b, last w N b := by
  have eq : (Ico 2 N).card = ∑ b, (treffer w N b).card :=
    card_eq_sum_card_fiberwise (f := w) (fun _ _ => mem_univ _)
  simp only [last, sum_add_distrib, sum_punkt, ← eq, Nat.card_Ico]
  omega

theorem sum_grund (F A : Finset (Fin k)) :
    ∑ b, grund F A b = 4 * F.card + 2 * A.card := by
  simp [grund, sum_add_distrib, Nat.mul_comm]

theorem sum_wert (F A : Finset (Fin k)) (z : Fin k) :
    ∑ b, wert F A z b = 4 * F.card + 2 * A.card + if z ∈ A then 2 else 0 := by
  simp only [wert, sum_add_distrib, sum_punkt, sum_grund]

/-- If a color has a lower witness from the start, only two further positions are possible from
level two on. -/
theorem zwei {w : ℕ → Fin k} {N : ℕ} {b : Fin k}
    (h : ∀ i ∈ treffer w N b, ∀ j ∈ treffer w N b, i < j → Eng 0 i j) :
    (treffer w N b).card ≤ 2 := by
  by_contra! bad
  obtain ⟨i, hi, j, _, l, hl, hij, hjl⟩ := drei bad
  have ii := (trifft.mp hi).1.1
  have e := (h i hi l hl (by omega)).2
  omega

end Gross.B
