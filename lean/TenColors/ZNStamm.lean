/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNRechnung

open Finset
namespace Kern.ZN

def good (z X : ℕ → W) (d : ℕ) : ℕ → Bool
  | 0 => true
  | b+1 => good z X d b && (List.range d).all fun q =>
      decide (z b q ≤ z (b+1) q) &&
      decide (X (b+1) q ≤ X (b+1) (q+1)) &&
      decide (charge q (z (b+1)) (z b) + X b q + z (b+1) q ≤ X (b+1) (q+1))

variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H S : Finset (Fin k)} {G : Orders d}
    {n : ℕ}

theorem dp_bound (h : System c P L H) (sl : S ⊆ L) (z X : ℕ → W)
    (b : ℕ) (sz : S.card = b) (nd : n ≤ d) (st : Stable G 0 n) (ok : good z X d b = true) :
    pay G (group c S) (z b) n ≤ X b n * G.card := by
  induction b generalizing S G n with
  | zero =>
    rw [card_eq_zero.mp sz]
    simp [pay, group, freq]
  | succ b ih =>
    simp only [good, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ok
    let w := z (b+1)
    induction n generalizing G with
    | zero => simp [pay]
    | succ q prev =>
      have qd : q < d := nd
      have m := ok.2 q qd
      have qn := Nat.le_of_lt qd
      let D := G
      have stable : Stable D 0 (q+1) := st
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
        let v := fun i => min (z b i) (w i)
        have cost := mark (G := E) (v := v) (w := w) h sl ts qd se
          (fun p hp => mem_treffer.mpr ⟨offen_iff.mpr (by rw [cut_size p q qd.le]; omega),
            hit p hp⟩)
          (fun i => min_le_right _ _)
        have smaller := ih (S := S.erase t) ((erase_subset _ _).trans sl)
          (by rw [card_erase_of_mem ts, sz]; omega) qn se ok.1
        have ve (i) (hi : i < q) : v i = z b i := min_eq_left (ok.2 i (by omega)).1.1
        have veq : pay E (group c (S.erase t)) (z b) q = pay E (group c (S.erase t)) v q := by
          exact sum_congr rfl fun i hi => by rw [ve i (mem_range.mp hi)]
        rw [veq] at smaller
        have same : charge q w v = charge q w (z b) := by
          unfold charge
          congr 1
          exact List.map_congr_left fun i hi => by rw [ve i (List.mem_range.mp hi)]
        have upper : charge q w v + X b q + w q ≤ X (b+1) (q+1) := by
          rw [same]
          exact m.2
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
        exact (prev qn se).trans (Nat.mul_le_mul_right _ m.1.2)

end Kern.ZN
