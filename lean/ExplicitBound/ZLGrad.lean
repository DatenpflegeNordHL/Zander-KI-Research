/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMoment

open Finset
open scoped BigOperators
namespace ZL
variable {d k B r n D K : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {W : Finset (Fin d)} {E : Finset (Finset (Fin d))} {ρ : ℚ}

def Grenze (K n r D : ℕ) (ρ : ℚ) : Prop :=
  4 ≤ r ∧ r < n ∧ 0 ≤ anteil r n 2 - kollision n r D / 18 ∧
  5 * (r:ℚ) + K * (n:ℚ) * anteil r n 2 <
    ρ * n.choose 2 * (anteil r n 2 - kollision n r D / 18)

def dicht (E : Finset (Finset (Fin d))) (n : ℕ) : ℚ := (E.card : ℚ) / n.choose 2

theorem Minimal.grad (m : Minimal B c P L) (sub : E ⊆ W.powersetCard 2)
    (arm : masse c L W ≤ K * W.card) (nW : W.card = n)
    (test : Grenze K n r D ρ) (gross : ρ ≤ dicht E n)
    (lim : ∀ b ∈ L, Grad W (fach c E b) D) : False := by
  subst n
  obtain ⟨ir, rw', pos, lt⟩ := test
  have p : (0:ℚ) < W.card.choose 2 := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ W.card)
  have size := (le_div_iff₀ p).mp gross
  apply lt.not_ge
  apply (mul_le_mul_of_nonneg_right size pos).trans
  apply le_trans _ (m.kappen sub arm (by omega) rw')
  have eq : E.card = ∑ b ∈ L, (fach c E b).card :=
    card_eq_sum_card_fiberwise (f := c) fun e he => m.paar (mem_powersetCard.mp (sub he)).2
  rw [eq, Nat.cast_sum, sum_mul, expect_sum_comm]
  exact sum_le_sum fun b hb => kante (lim b hb) (Subset.trans (filter_subset _ _) sub) ir rw'.le

def bin (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => bin n i * (n-i) / (i+1)

theorem bin_eq (n i : ℕ) : n.choose i = bin n i := by
  induction i with
  | zero => simp [bin]
  | succ i ih =>
    rw [bin, ← ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

theorem grenzen : Grenze 600 3800000 1347 23 (113/10000) ∧
    Grenze 600 36000000000 328 3800000 (91/2000) ∧
    Grenze 600 800000000000 16 36000000000 1 := by
  simp only [Grenze, kollision, anteil, bin_eq]
  decide +kernel

end ZL
