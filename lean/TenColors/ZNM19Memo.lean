/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNGruppe

open Finset
namespace Kern.ZN
def memo (z : Fees) : ℕ → ℕ → ℕ → W → ℕ
  | 0, _, _, _ => 0
  | b+1, a, n, w => groesstes (List.range n) fun q =>
    if w q = 0 then 0 else
    let v := rest z b a q w
    charge q w v + memo z b (a*32+q+1) q v + w q

variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H S : Finset (Fin k)} {G : Orders d}
    {q n : ℕ} {w v : W}

theorem memo_bound (h : System c P L H) (sl : S ⊆ L) (z : Fees)
    (b a : ℕ) (sz : S.card = b) (nd : n ≤ d) (st : Stable G 0 n) :
    pay G (group c S) w n ≤ memo z b a n w * G.card := by
  induction b generalizing S a G n w with
  | zero =>
    rw [card_eq_zero.mp sz]
    simp [pay, group, freq, memo]
  | succ b ih =>
    suffices aux : ∀ m ≤ n, ∀ D : Orders d, Stable D 0 m →
        pay D (group c S) w m ≤ memo z (b+1) a n w * D.card from aux n le_rfl G st
    intro m
    induction m with
    | zero => simp [pay]
    | succ q prev =>
      intro qn D stable
      have qd : q < d := by omega
      refine by_groups (fun p => c (cut p q)) fun t => ?_
      let E := D.filter (fun p => c (cut p q) = t)
      change pay E _ _ _ ≤ _ * E.card
      have se : Stable E 0 q := by
        intro p hp r eq
        obtain ⟨pD, e⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨stable p pD r (fun i a => eq i (by omega)),
          by rw [← eq q (.inr le_rfl)]; exact e⟩
      have hit (p) (hp : p ∈ E) : c (cut p q) = t := (mem_filter.mp hp).2
      have ext : pay E (group c S) w (q+1) =
          pay E (group c S) w q + w q * freq E (group c S) q := sum_range_succ _ q
      rw [ext]
      by_cases good : w q ≠ 0 ∧ t ∈ S ∧ 0 < q
      · obtain ⟨nw, ts, q0⟩ := good
        let v := rest z b a q w
        have cost := mark (G := E) (v := v) (w := w) h sl ts qd se
          (fun p hp => mem_treffer.mpr ⟨offen_iff.mpr (by rw [cut_size p q qd.le]; omega),
            hit p hp⟩)
          (fun i => by unfold v rest; split <;> simp)
        have smaller := ih (S := S.erase t) ((erase_subset _ _).trans sl) (a*32+q+1)
          (by rw [card_erase_of_mem ts, sz]; omega) qd.le se (w := v)
        have upper : charge q w v + memo z b (a*32+q+1) q v + w q ≤ memo z (b+1) a n w := by
          rw [memo]
          exact le_trans (by simp only [v, ite_eq_right nw]; exact le_rfl)
            (le_groesstes (List.mem_range.mpr (show q < n by omega)))
        refine le_trans ?_ (Nat.mul_le_mul_right E.card upper)
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (cost.trans (Nat.add_le_add_left smaller _))
          (Nat.mul_le_mul_left _ (card_filter_le _ _))
      · have zero : w q * freq E (group c S) q = 0 := by
          by_cases nw : w q = 0
          · rw [nw, zero_mul]
          have no : freq E (group c S) q = 0 := by
            refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp hx => ?_)
            obtain ⟨o, mem⟩ := mem_group.mp hx
            rw [hit p hp] at mem
            exact good ⟨nw, mem, by have := o.card_pos; rwa [cut_size p q qd.le] at this⟩
          rw [no, mul_zero]
        rw [zero, add_zero]
        exact prev (by omega) E se

end Kern.ZN
