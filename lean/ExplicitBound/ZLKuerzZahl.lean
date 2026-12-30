/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLProfilGrad

open Finset
namespace ZL.Kuerz
variable {α : Type*} {n S D I b H m : ℕ}

theorem zwei_zahl (cauchy : S^2 ≤ n * (I*S + H*m^2))
    (grad : S ≤ m*D) (schwelle : n*H ≤ b^2) :
    (D+b) * (S-b*m) ≤ n*I*D := by
  by_cases h : b*m < S
  · have eq : S-b*m + b*m = S := Nat.sub_add_cancel h.le
    let A := S-b*m
    change A + b*m = S at eq
    have stark : (S+b*m) * A ≤ n * I * S := by
      have aux : S^2 ≤ n*I*S+b^2*m^2 :=
        cauchy.trans (by rw [mul_add, ← mul_assoc, ← mul_assoc]; gcongr)
      rw [← eq] at aux ⊢
      nlinarith only [aux]
    apply le_of_mul_le_mul_right _ (show 0 < S by omega)
    change (D+b)*A*S ≤ _
    calc
      _ = D*A*S + (b*A)*S := by ring
      _ ≤ D*A*S + (b*A)*(m*D) := by gcongr
      _ = (S+b*m)*A*D := by ring
      _ ≤ n*I*S*D := Nat.mul_le_mul_right _ stark
      _ = _ := by ring
  · rw [Nat.sub_eq_zero_of_le (not_lt.mp h),mul_zero]
    exact Nat.zero_le _

theorem kubik (Y : Finset α) (r : α → ℕ) :
    (∑ y ∈ Y, r y)^3 ≤ Y.card^2 * ∑ y ∈ Y, (r y)^3 := by
  have sq : (∑ y ∈ Y, r y)^2 ≤ Y.card * ∑ y ∈ Y, (r y)^2 := by
    simpa only [Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s := Y) (f := r)
  have st : (∑ y ∈ Y, (r y)^2)^2 ≤ (∑ y ∈ Y, r y) * ∑ y ∈ Y, (r y)^3 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul Y (r := fun y => (r y)^2)
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ _ => le_of_eq (by ring))
  rcases Nat.eq_zero_or_pos (∑ y ∈ Y, r y) with h|h
  · simp [h]
  apply le_of_mul_le_mul_right _ h
  calc
    _ = ((∑ y ∈ Y, r y)^2)^2 := by ring
    _ ≤ (Y.card * ∑ y ∈ Y, (r y)^2)^2 := Nat.pow_le_pow_left sq _
    _ = Y.card^2 * (∑ y ∈ Y, (r y)^2)^2 := by rw [mul_pow]
    _ ≤ Y.card^2 * ((∑ y ∈ Y, r y) * ∑ y ∈ Y, (r y)^3) := Nat.mul_le_mul_left _ st
    _ = _ := by ring

theorem drei_zahl (Y : Finset α) (g : α → ℕ)
    (tripel : (∑ y ∈ Y, (g y - 2*I)^3) ≤ H*m^3)
    (schwelle : Y.card^2*H ≤ b^3) :
    (∑ y ∈ Y, g y) - b*m ≤ 2*Y.card*I := by
  have z := (kubik Y fun y => g y - 2*I).trans (Nat.mul_le_mul_left _ tripel)
  rw [← mul_assoc] at z
  have l := z.trans (Nat.mul_le_mul_right _ schwelle)
  rw [← mul_pow] at l
  have h : (∑ y ∈ Y, (g y - 2*I)) ≤ b*m := by
    by_contra! h
    exact l.not_gt (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0))
  have p := sum_le_sum (s := Y) (f := g) (g := fun y => g y - 2*I + 2*I)
    fun y _ => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at p
  rw [show 2*Y.card*I = Y.card*(2*I) by ring]
  omega

end ZL.Kuerz
