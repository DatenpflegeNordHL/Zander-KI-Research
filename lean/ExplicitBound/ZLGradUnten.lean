/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGrossgrad

open Finset
namespace ZL.Zahl
variable {d k B r n t b : ℕ} {c : Finset (Fin d) → Fin k} {a : Fin k} {P L : Finset (Fin k)}
  {W U : Finset (Fin d)} {x : Fin d} {p : Parameter} {ρ : ℚ}

theorem gradUnten (m : Minimal B c P L) (g : Gebiet p c L U)
    (ne : 0 < U.card) (cap : Deckel c (U.powersetCard 2) U t)
    (sq : U.card^2*p.H ≤ b^3) (test : Paar p.K U.card b p.j ρ)
    (preis : 4*(r:ℚ) ≤ U.card - (1:ℚ) - ρ*U.card) : r ≤ t := by
  obtain ⟨G,sub,degree,loss⟩ := Kuerz.frei g.drei Subset.rfl Subset.rfl
    (innen_gegen Subset.rfl) cap sq
  have gf : G ⊆ fremd c ∅ U := by simpa [fremd] using sub
  have pay := test.wert m gf g.null degree le_rfl
  rw [card_powersetCard] at loss
  have lo : U.card*(U.card-1) ≤ 2*G.card + 4*U.card*t := by
    have h := Nat.two_mul_choose_two U.card
    have eq : 4*U.card*t = 2*(2*U.card*t) := by ring
    omega
  have bound : (U.card:ℚ) * ((U.card-1:ℕ):ℚ) ≤ 2*(G.card:ℚ) + 4*U.card*t := by
    exact_mod_cast lo
  rw [Nat.cast_sub (show 1 ≤ U.card from ne),Nat.cast_one] at bound
  have np : 0 < (U.card:ℚ) := by exact_mod_cast ne
  have h : (r:ℚ) ≤ t := by
    apply le_of_mul_le_mul_left _ np
    linarith only [bound,pay,mul_le_mul_of_nonneg_right preis np.le]
  exact_mod_cast h

end ZL.Zahl
