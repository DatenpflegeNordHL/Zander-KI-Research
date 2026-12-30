/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

open Finset
namespace Kern.ZN
abbrev Orders (d : ℕ) := Finset (Equiv.Perm (Fin d))
abbrev Fam (d : ℕ) := Finset (Finset (Fin d))
abbrev W := ℕ → ℕ
variable {d k : ℕ} {G : Orders d} {M : Fam d} {n : ℕ} {w : W}

def pay (G : Orders d) (M : Fam d) (w : W) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, w i * freq G M i

theorem pay_zero (M : Fam d) (w : W) (n : ℕ) : pay ∅ M w n = 0 := by
  simp [pay, freq]

theorem pay_split {α : Type} [DecidableEq α] (f : Equiv.Perm (Fin d) → α)
    {I : Finset α} (all : ∀ p ∈ G, f p ∈ I) :
    pay G M w n = ∑ t ∈ I, pay (G.filter fun p => f p = t) M w n := by
  unfold pay
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  unfold freq
  congr 1
  rw [card_eq_sum_card_fiberwise (f := f) (t := I) (fun p hp => all p (mem_filter.mp hp).1)]
  exact sum_congr rfl fun t _ => congrArg card (filter_comm _ _ _)

theorem by_groups {α : Type} [DecidableEq α] (f : Equiv.Perm (Fin d) → α)
    {b : ℕ} (each : ∀ t, pay (G.filter fun p => f p = t) M w n ≤
      b * (G.filter fun p => f p = t).card) : pay G M w n ≤ b * G.card := by
  have all : ∀ p ∈ G, f p ∈ G.image f := fun _ h => mem_image_of_mem f h
  rw [pay_split f all]
  exact (sum_le_sum (fun t _ => each t)).trans (by
    rw [← mul_sum, ← card_eq_sum_card_fiberwise all])

theorem rate {i j r : ℕ} {lo hi : Bool} (hc : Schmal M lo hi)
    (hj : j ≤ d) (ir : i ≤ r) (rj : r ≤ j) (st : Stable G i j)
    (l : ∀ p ∈ G, cut p i ∈ M ∨ (cut p i = ∅ ∧ lo = true))
    (h : ∀ p ∈ G, cut p j ∈ M ∨ (cut p j = univ ∧ hi = true)) (v : ℕ) :
    v * freq G M r ≤ satz 1 v (j-i) (r-i) * G.card := by
  have triv : freq G M r ≤ 5 * G.card :=
    (card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [← one_mul (v * freq G M r)]
  refine satz_spec 1 v (by omega) (card_filter_le _ _) ?_
  by_cases a : i = r
  · rwa [a, Nat.sub_self, Nat.choose_zero_right, one_mul]
  by_cases b : r = j
  · rw [b, Nat.choose_self, one_mul, ← b]; exact triv
  rw [band_count M hj ir rj st]
  refine le_trans (sum_le_sum ?_) ((sum_const_nat (s := G) (m := 5)
    (fun _ _ => rfl)).le.trans (Nat.mul_comm _ _).le)
  intro p hp
  exact hc _ _ (cut_mono p (by omega)) (l p hp) (h p hp) r
    (by rw [cut_size p i (by omega)]; omega) (by rw [cut_size p j hj]; omega)

def group (c : Finset (Fin d) → Fin k) (S : Finset (Fin k)) : Fam d :=
  univ.filter (fun x => Offen x ∧ c x ∈ S)

theorem mem_group {c : Finset (Fin d) → Fin k} {S : Finset (Fin k)} {x : Finset (Fin d)} :
    x ∈ group c S ↔ Offen x ∧ c x ∈ S := by simp [group]

theorem freq_erase (G : Orders d) (c : Finset (Fin d) → Fin k)
    {S : Finset (Fin k)} {t : Fin k} (ht : t ∈ S) (i : ℕ) :
    freq G (group c S) i = freq G (treffer c t) i + freq G (group c (S.erase t)) i := by
  let A := G.filter (fun p => cut p i ∈ group c S)
  have f : (A.filter (fun p => c (cut p i) = t)) =
      G.filter (fun p => cut p i ∈ treffer c t) := by
    ext p
    simp only [A, mem_filter, mem_group, mem_treffer]
    grind
  have g : (A.filter (fun p => c (cut p i) ≠ t)) =
      G.filter (fun p => cut p i ∈ group c (S.erase t)) := by
    ext p
    simp only [A, mem_filter, mem_group, mem_erase]
    tauto
  have := card_filter_add_card_filter_not (s := A) (fun p => c (cut p i) = t)
  rw [f,g] at this
  exact this.symm

end Kern.ZN
