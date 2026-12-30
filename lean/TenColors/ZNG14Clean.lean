/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14Farbe

open Finset
namespace Kern.ZN.G14
abbrev perm := Equiv.Perm (Fin 14)
abbrev D : Orders 14 := univ

theorem quota (M : Family) {i m : ℕ} (hi : i ≤ 14) (hm : M.card ≤ m) :
    Nat.choose 14 i * freq D M i ≤ m * D.card := by
  rw [uniform M hi]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hm)

theorem arith (x y z n : ℕ) (a : 2002*x ≤ 943*n) (b : 2002*y ≤ 943*n)
    (c : 3432*z ≤ 30*n) (pos : 0 < n) (e : n ≤ x + y + 6*z) : False := by omega

theorem cover (A B C : Family) (U : Orders 14)
    (h : ∀ p : perm, cut p 5 ∉ A → cut p 9 ∉ B → ∃ x ∈ band (cut p 5) (cut p 9) 7, x ∈ C) :
    U.card ≤ freq U A 5 + freq U B 9 +
      ∑ p ∈ U, ((band (cut p 5) (cut p 9) 7).filter fun x => x ∈ C).card := by
    have eq (M : Family) (r) : freq U M r = ∑ p ∈ U, if cut p r ∈ M then 1 else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one];rfl
    rw [eq,eq,← sum_add_distrib,← sum_add_distrib]
    apply le_trans (b := ∑ _p ∈ U, (1 : ℕ)) (by rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one])
    refine sum_le_sum fun p _ => ?_
    split_ifs with i j j <;> try omega
    obtain ⟨x,m,n⟩ := h p i j
    exact (by simp only [Nat.zero_add];exact card_pos.mpr ⟨x,mem_filter.mpr ⟨m,n⟩⟩)

theorem clean (A B C : Family) (ha : A.card ≤ 943) (hb : B.card ≤ 943) (hc : C.card ≤ 30) :
    ∃ p : perm, cut p 5 ∉ A ∧ cut p 9 ∉ B ∧ ∀ x ∈ band (cut p 5) (cut p 9) 7, x ∉ C := by
  by_contra! h
  have a := quota A (i := 5) (by decide) ha
  have b := quota B (i := 9) (by decide) hb
  have c := quota C (i := 7) (by decide) hc
  rw [show Nat.choose 14 5 = 2002 by decide] at a
  rw [show Nat.choose 14 9 = 2002 by decide] at b
  rw [show Nat.choose 14 7 = 3432 by decide] at c
  have pos : 0 < D.card := card_pos.mpr univ_nonempty
  have e : D.card ≤ freq D A 5 + freq D B 9 + 6 * freq D C 7 := by
    have q := band_count (A := D) (i := 5) (j := 9) (k := 7) C (by decide) (by decide)
      (by decide) (fun _ _ _ _ => mem_univ _)
    rw [show Nat.choose (9-5) (7-5) = 6 by decide] at q
    rw [q]
    exact cover A B C D h
  exact arith _ _ _ _ a b c pos e
