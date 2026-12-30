/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLVorratZahl
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open Finset
open scoped BigOperators
namespace ZL
variable {α β : Type*} [DecidableEq α] {W T : Finset α} {x : α}
    {p : α → ℚ} {f g : Finset α → ℚ}

def Zul (W : Finset α) (p : α → ℚ) : Prop :=
  ∀ x ∈ W, 0 ≤ p x ∧ p x ≤ 1

def zug (W : Finset α) (p : α → ℚ) (f : Finset α → ℚ) : ℚ :=
  ∑ T ∈ W.powerset, ((∏ x ∈ T, p x) * ∏ x ∈ W \ T, (1-p x)) * f T

theorem zug_add (W : Finset α) (p : α → ℚ) (f g : Finset α → ℚ) :
    zug W p (fun T => f T + g T) = zug W p f + zug W p g := by
  simp only [zug, mul_add, sum_add_distrib]

theorem zug_sub (W : Finset α) (p : α → ℚ) (f g : Finset α → ℚ) :
    zug W p (fun T => f T - g T) = zug W p f - zug W p g := by
  simp only [zug, mul_sub, sum_sub_distrib]

theorem zug_mul (W : Finset α) (p : α → ℚ) (c : ℚ) (f : Finset α → ℚ) :
    zug W p (fun T => c * f T) = c * zug W p f := by
  unfold zug
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem zug_sum (W : Finset α) (p : α → ℚ) (R : Finset β) (g : Finset α → β → ℚ) :
    zug W p (fun T => ∑ j ∈ R, g T j) = ∑ j ∈ R, zug W p (fun T => g T j) := by
  simp only [zug, mul_sum]
  rw [sum_comm]

theorem zug_const (W : Finset α) (p : α → ℚ) (c : ℚ) : zug W p (fun _ => c) = c := by
  unfold zug
  rw [← sum_mul, ← Finset.prod_add p (fun x => 1-p x)]
  simp

theorem zug_congr (p : α → ℚ) (eq : ∀ X ⊆ W, f X = g X) : zug W p f = zug W p g :=
  sum_congr rfl fun _ h => congrArg (_ * ·) (eq _ (mem_powerset.mp h))

theorem Zul.mono (h : Zul W p) (le : ∀ X ⊆ W, f X ≤ g X) : zug W p f ≤ zug W p g := by
  apply sum_le_sum
  intro T ht
  have tw := mem_powerset.mp ht
  exact mul_le_mul_of_nonneg_left (le _ tw) (mul_nonneg
    (prod_nonneg fun x a => (h x (tw a)).1)
    (prod_nonneg fun x a => sub_nonneg.mpr (h x (mem_sdiff.mp a).1).2))

theorem zug_leer (p : α → ℚ) (f : Finset α → ℚ) : zug ∅ p f = f ∅ := by simp [zug]

theorem zug_insert (hx : x ∉ W) (p : α → ℚ) (f : Finset α → ℚ) :
    zug (insert x W) p f = (1-p x) * zug W p f +
        p x * zug W p (fun T => f (insert x T)) := by
  unfold zug
  rw [sum_powerset_insert hx, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro T ht
    have xt : x ∉ T := fun a => hx (mem_powerset.mp ht a)
    have diff : insert x W \ T = insert x (W \ T) := by
      ext y
      by_cases e : y = x <;> simp [e,xt]
    rw [diff, prod_insert (fun h => hx (mem_sdiff.mp h).1)]
    ring
  · apply sum_congr rfl
    intro T ht
    have xt : x ∉ T := fun a => hx (mem_powerset.mp ht a)
    have diff : insert x W \ insert x T = W \ T := by
      ext y
      by_cases e : y = x <;> simp [e,hx]
    rw [diff, prod_insert xt]
    ring

end ZL
