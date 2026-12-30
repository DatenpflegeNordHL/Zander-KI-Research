/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNGruppe

open Finset
namespace Kern.ZN

variable {d n : ℕ} {M : Fam d} {G : Orders d}
def marks (M : Fam d) (n : ℕ) (p : Equiv.Perm (Fin d)) :=
  (range (n+1)).filter fun i => cut p i ∈ M

def ends (M : Fam d) (n : ℕ) (p : Equiv.Perm (Fin d)) : ℕ × ℕ :=
  if h : (marks M n p).Nonempty then ((marks M n p).min' h, (marks M n p).max' h)
  else (n+1,n+1)

theorem ends_iff {p : Equiv.Perm (Fin d)} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ends M n p = (i,j) ↔ cut p i ∈ M ∧ cut p j ∈ M ∧
      ∀ k ≤ n, cut p k ∈ M → i ≤ k ∧ k ≤ j := by
  unfold ends
  by_cases hn : (marks M n p).Nonempty
  · rw [dite_eq_left hn, Prod.ext_iff, min'_eq_iff, max'_eq_iff]
    simp only [marks, mem_filter, mem_range, Nat.lt_succ_iff, hi, hj, true_and, and_imp]
    grind
  · rw [dite_eq_right hn]
    constructor
    · intro e
      have : n+1 = i := congrArg Prod.fst e
      omega
    · intro h
      exact (hn ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), h.1⟩⟩).elim

theorem free_bound {s : Bool} {lo hi : Bool} (hc : Schmal M lo hi)
    (st : Stable G 0 n) (nd : n ≤ d) (obs : ∀ p ∈ G, cut p n ∈ M ↔ s = true) (w : W) :
    pay G M w (n+1) ≤ hoechst 1 w (List.range (n+1))
      (if s then [n] else List.range n) * G.card := by
  refine by_groups (ends M n) ?_
  rintro ⟨i,j⟩
  let D := G.filter (fun p => ends M n p = (i,j))
  change pay D _ _ _ ≤ _ * D.card
  by_cases any : ∃ p ∈ D, ∃ r ≤ n, cut p r ∈ M
  · obtain ⟨p,hp,r,rn,hr⟩ := any
    obtain ⟨pG,pe⟩ := mem_filter.mp hp
    have hn : (marks M n p).Nonempty := ⟨r, mem_filter.mpr ⟨mem_range.mpr (by omega),hr⟩⟩
    rw [ends, dite_eq_left hn, Prod.mk.injEq] at pe
    have il : i ≤ n := by
      rw [← pe.1]; exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (min'_mem _ hn)).1)
    have jl : j ≤ n := by
      rw [← pe.2]; exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (max'_mem _ hn)).1)
    have info (u) (hu : u ∈ D) := (ends_iff il jl).mp (mem_filter.mp hu).2
    have ij := ((info p hp).2.2 i il (info p hp).1).2
    have inB : j ∈ (if s then [n] else List.range n) := by
      split
      · next hs =>
        have := ((info p hp).2.2 n le_rfl ((obs p pG).mpr hs)).2
        simp [show j = n by omega]
      · next hs =>
        refine List.mem_range.mpr (lt_of_le_of_ne jl fun e => hs ((obs p pG).mp ?_))
        rw [← e]
        exact (info p hp).2.1
    have stable : Stable D i j := by
      intro u hu v eq
      obtain ⟨a,b,c⟩ := info u hu
      refine mem_filter.mpr ⟨st u (mem_filter.mp hu).1 v (fun k h => eq k (by omega)),
        (ends_iff il jl).mpr ⟨by rwa [← eq i (.inl le_rfl)], by rwa [← eq j (.inr le_rfl)], ?_⟩⟩
      intro k kn km
      by_cases good : i ≤ k ∧ k ≤ j
      · exact good
      · apply c k kn
        rwa [eq k (by omega)]
    have sub : (range (j-i+1)).image (i + ·) ⊆ range (n+1) := by
      intro k hk
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
      have := mem_range.mp hl
      exact mem_range.mpr (by omega)
    unfold pay
    rw [← sum_subset sub, sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (preis_le (List.mem_range.mpr (by omega)) inB ij))
      unfold preis
      rw [list_sum, sum_mul]
      refine sum_le_sum fun l hl => ?_
      have := mem_range.mp hl
      have b := rate hc (jl.trans nd) (Nat.le_add_right i l) (by omega) stable
        (fun u hu => .inl (info u hu).1) (fun u hu => .inl (info u hu).2.1) (w (i+l))
      rwa [Nat.add_sub_cancel_left] at b
    · intro k hk notin
      have zero : freq D M k = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun u hu hit => notin ?_)
        have := (info u hu).2.2 k (Nat.le_of_lt_succ (mem_range.mp hk)) hit
        exact mem_image.mpr ⟨k-i, mem_range.mpr (by omega), by omega⟩
      rw [zero,mul_zero]
  · have zero (r) (hr : r ∈ range (n+1)) : freq D M r = 0 := by
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp h => ?_)
      exact any ⟨p,hp,r,Nat.le_of_lt_succ (mem_range.mp hr),h⟩
    exact (sum_eq_zero (fun r hr => by rw [zero r hr, mul_zero])).le.trans (Nat.zero_le _)

end Kern.ZN
