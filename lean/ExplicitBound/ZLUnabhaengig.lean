/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLZiehen

open Finset
open scoped BigOperators
namespace ZL
variable {α : Type*} [DecidableEq α] {W T A : Finset α} {x : α}
    {p : α → ℚ} {f g : Finset α → ℚ}

theorem zug_punkt (hx : x ∈ W) (p : α → ℚ) (f : Finset α → ℚ) :
    zug W p (fun T => if x ∈ T then f T else 0) =
      p x * zug W p (fun T => f (insert x T)) := by
  let V := W.erase x
  have xv : x ∉ V := notMem_erase _ _
  rw [← insert_erase hx, zug_insert xv, zug_insert xv]
  have no : zug V p (fun T => if x ∈ T then f T else 0) = 0 := by
    refine (zug_congr p (g := fun _ => 0) (fun T tv => ite_eq_right (fun a => xv (tv a)))).trans
      (zug_const V p 0)
  rw [no]
  simp only [mem_insert_self, ite_true, insert_idem]
  ring

theorem zug_ein (h : A ⊆ W) (p : α → ℚ) (f : Finset α → ℚ) :
    zug W p (fun T => if A ⊆ T then f T else 0) =
      (∏ x ∈ A, p x) * zug W p (fun T => f (A ∪ T)) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x A hx ih =>
    obtain ⟨xw,aw⟩ := insert_subset_iff.mp h
    let g (T : Finset α) := if A ⊆ T then f T else 0
    have e (T) : (if insert x A ⊆ T then f T else 0) = if x ∈ T then g T else 0 := by
      by_cases xx : x ∈ T <;> simp [g,insert_subset_iff,xx]
    have eq (T : Finset α) : g (insert x T) =
        if A ⊆ T then f (insert x T) else 0 := by
      have q : A ⊆ insert x T ↔ A ⊆ T := by
        exact ⟨fun u y hy => (mem_insert.mp (u hy)).resolve_left (fun e => hx (e ▸ hy)),
          fun u => u.trans (subset_insert _ _)⟩
      simp only [g,q]
    simp_rw [e, zug_punkt xw, eq]
    rw [ih aw (fun T => f (insert x T)), prod_insert hx, mul_assoc]
    simp [insert_union]

theorem zug_enthaelt (h : A ⊆ W) (p : α → ℚ) :
    zug W p (fun T => if A ⊆ T then 1 else 0) = ∏ x ∈ A, p x := by
  rw [zug_ein h p (fun _ => 1), zug_const, mul_one]

theorem zug_zahl (W : Finset α) (p : α → ℚ) :
    zug W p (fun T => (T.card:ℚ)) = ∑ x ∈ W, p x := by
  induction W using Finset.induction_on with
  | empty => simp [zug_leer]
  | @insert x W hx ih =>
    have e : zug W p (fun T => ((insert x T).card:ℚ)) =
        zug W p (fun T => (T.card:ℚ)+1) := by
      apply zug_congr
      intro T tw
      rw [card_insert_of_notMem (fun a => hx (tw a))]
      push_cast
      rfl
    rw [zug_insert hx, e, zug_add, ih, zug_const, sum_insert hx]
    ring

theorem zug_duenn (W : Finset α) (p q : α → ℚ) (f : Finset α → ℚ) :
    zug W p (fun T => zug T q f) = zug W (fun x => p x * q x) f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [zug_leer]
  | @insert x W hx ih =>
    have e : zug W p (fun T => zug (insert x T) q f) =
        zug W p (fun T => (1-q x) * zug T q f + q x * zug T q (fun Y => f (insert x Y))) := by
      apply zug_congr
      intro T tw
      exact zug_insert (fun h => hx (tw h)) _ _
    rw [zug_insert hx, zug_insert hx, e, zug_add, zug_mul, zug_mul, ih, ih]
    ring

end ZL
