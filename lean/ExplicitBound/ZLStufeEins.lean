/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLAuswahl
import ExplicitBound.ZLMuster
import FixedGap.Average
import FixedGap.Descent

open Finset Reduction Stack Abstand
namespace ZL

theorem beschraenktVon (P : ℕ)
    (aus : ∀ r k (c : Cube r → Fin k), Extremal c → ¬ Auswahl c (P + 1)) :
    ∀ r k (c : Cube r → Fin k), Extremal c → r < dimension (P + 1) := by
  intro r k c E
  by_contra big
  exact aus r k c E (ZL.auswahl (P + 1) P.succ_pos r (not_lt.mp big) k c (mittel E))

theorem beschraenkt : ∀ r k (c : Cube r → Fin k), Extremal c →
    r < dimension (ram (2 ^ 67584) 8 (1568 + 8) + 1) :=
  beschraenktVon (ram (2 ^ 67584) 8 (1568 + 8)) keinMuster

theorem ausZwang (C : ℕ) (trifft : ∀ k, 1 ≤ k → ∀ c : Cube (4 * k + C) → Fin k, Raute 6 c) :
    ∀ k, 1 ≤ k → R 5 k ≤ R 6 k ∧ R 6 k ≤ 4 * k + C := by
  intro k hk
  have six : 4 * k + C ∈ {n | ∀ c : Cube n → Fin k, Raute 6 c} := trifft k hk
  have five : R 6 k ∈ {n | ∀ c : Cube n → Fin k, Raute 5 c} :=
    fun c => raute_mono (by decide) (Nat.sInf_mem ⟨_, six⟩ c)
  exact ⟨Nat.sInf_le five, Nat.sInf_le six⟩

theorem ausGrenze (B : ℕ) (gr : ∀ r k (c : Cube r → Fin k), Extremal c → r < B) :
    ∀ k, 1 ≤ k → R 5 k ≤ R 6 k ∧ R 6 k ≤ 4 * k + B := by
  apply ausZwang
  intro k _ c
  by_contra free
  have h := abstieg B gr _ _ c free
  have p := preis c free
  omega

theorem stufeEins : ∀ k, 1 ≤ k → R 5 k ≤ R 6 k ∧
    R 6 k ≤ 4 * k + dimension (ram (2 ^ 67584) 8 (1568 + 8) + 1) :=
  ausGrenze (dimension (ram (2 ^ 67584) 8 (1568 + 8) + 1)) beschraenkt

theorem stufeEins_fuenf : ∀ k, 1 ≤ k →
    R 5 k ≤ 4 * k + dimension (ram (2 ^ 67584) 8 (1568 + 8) + 1) :=
  fun k hk => (stufeEins k hk).1.trans (stufeEins k hk).2

end ZL
