/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKuerzZahl

open Finset
namespace ZL.Kuerz
variable {α β γ : Type*} [DecidableEq α] [DecidableEq γ]
  {I H : ℕ} {Y : Finset β} {V : Finset α} {R : β → Finset α} {f : α → γ}

theorem spalten (Y : Finset β) (V : Finset α) (R : β → Finset α) (sub : ∀ y ∈ Y, R y ⊆ V) :
    ∑ y ∈ Y, (R y).card = ∑ x ∈ V, (Y.filter (fun y => x ∈ R y)).card := by
  have eq (y) (hy : y ∈ Y) : (R y).card = ∑ x ∈ V, if x ∈ R y then 1 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub y hy)]
    simp
  rw [sum_congr rfl eq,sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_filter]; simp

def anders (f : α → γ) (V : Finset α) :=
  (V ×ˢ V).filter fun z => f z.1 ≠ f z.2

def bunt (f : α → γ) (V : Finset α) :=
  (anders f V ×ˢ V).filter fun z => f z.2 ≠ f z.1.1 ∧ f z.2 ≠ f z.1.2

def Eingang (f : α → γ) (V : Finset α) (I : ℕ) : Prop :=
  ∀ c, (V.filter fun a => f a = c).card ≤ I

theorem boole_nat {ι : Type*} (Z : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∑ z ∈ Z, if p z then (1:ℕ) else 0) = (Z.filter p).card := by
  rw [← sum_filter]
  simp

omit [DecidableEq α] in
theorem paar (ein : Eingang f V I) :
    V.card ^ 2 ≤ I * V.card + (anders f V).card := by
  have eq : ((V ×ˢ V).filter fun z => f z.1 = f z.2).card =
      ∑ y ∈ V, (V.filter fun x => f x = f y).card := by
    rw [← boole_nat, sum_product, sum_comm]
    exact sum_congr rfl fun y _ => by rw [boole_nat]
  have le : (∑ y ∈ V, (V.filter fun x => f x = f y).card) ≤ I * V.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun y _ => ein _
  rw [← eq] at le
  have split := card_filter_add_card_filter_not (s := V ×ˢ V) (fun z => f z.1 = f z.2)
  rw [card_product] at split
  unfold anders
  rw [sq,← split]
  exact Nat.add_le_add_right le _

theorem tripel (ein : Eingang f V I) :
    (V.card - 2*I)^3 ≤ (bunt f V).card := by
  have punkt (a : α × α) : V.card - 2*I ≤
      (V.filter (fun z => f z ≠ f a.1 ∧ f z ≠ f a.2)).card := by
    let A := V.filter fun z => f z = f a.1
    let B := V.filter fun z => f z = f a.2
    have le : (A ∪ B).card ≤ I + I := (card_union_le _ _).trans (Nat.add_le_add (ein _) (ein _))
    let S := V.filter (fun z => f z ≠ f a.1 ∧ f z ≠ f a.2)
    have sub : V ⊆ S ∪ (A ∪ B) := by
      intro z hz
      by_cases x : f z = f a.1
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,x⟩))
      by_cases y : f z = f a.2
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,y⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨hz,x,y⟩)
    have cc := (card_le_card sub).trans (card_union_le _ _)
    change V.card - 2*I ≤ S.card
    omega
  have small : (V.card - 2*I)^2 ≤ (anders f V).card := by
    by_cases h : 2*I ≤ V.card
    · have eq : V.card - 2*I + 2*I = V.card := Nat.sub_add_cancel h
      have s := paar ein
      have ll := Nat.mul_le_mul_right V.card (show I ≤ V.card by omega)
      have t : (V.card-2*I) * V.card + I*V.card ≤ V.card^2 := by
        rw [← add_mul,sq]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [sq]
      apply (Nat.mul_le_mul_left (V.card-2*I) (Nat.sub_le V.card (2*I))).trans
      omega
    · simp [Nat.sub_eq_zero_of_le (not_le.mp h).le]
  unfold bunt
  rw [← boole_nat, sum_product, pow_succ]
  apply (Nat.mul_le_mul_right _ small).trans
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun a _ => by rw [boole_nat]; exact punkt a

end ZL.Kuerz
