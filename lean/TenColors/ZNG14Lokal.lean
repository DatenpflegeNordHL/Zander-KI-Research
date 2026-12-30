/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14BitAlle

open Finset
namespace Kern.ZN.G14
abbrev X := Finset (Fin 14)
abbrev Family := Finset X
def cnt (E : Family) (V : X) := ∑ e ∈ powersetCard 2 V, bit (decide (e ∈ E))
def B (E : Family) (V : X) := bad (cnt E V)
def main (E : Family) (V : X) :=
  1000000 * (∑ A ∈ powersetCard 5 V, B E A) +
    (∑ A ∈ powersetCard 4 V, left (cnt E A)) ≤
  2737110 + (∑ A ∈ powersetCard 4 V, right (cnt E V) (cnt E A) (bit (decide (V \ A ∈ E))))

theorem splitSum (n : ℕ) {x : Fin 14} {S : X} (h : x ∉ S) (f : X → ℕ) :
    (∑ A ∈ powersetCard (n+1) (insert x S), f A) =
      (∑ A ∈ powersetCard n S, f (insert x A)) + ∑ A ∈ powersetCard (n+1) S, f A := by
  have ht (A) (ha : A ∈ powersetCard n S) : x ∉ A :=
    fun m => h ((mem_powersetCard.mp ha).1 m)
  rw [powersetCard_succ_insert h, sum_union, Nat.add_comm]
  · congr 1
    exact sum_image (fun A a B b e => by
      have q := congrArg (fun U : X => U.erase x) e
      simpa only [erase_insert (ht A a),erase_insert (ht B b)] using q)
  · refine disjoint_left.mpr ?_
    intro A a k
    obtain ⟨T,_,rfl⟩ := mem_image.mp k
    exact h ((mem_powersetCard.mp a).1 (mem_insert_self _ _))

theorem emptySum (n : ℕ) (f : X → ℕ) :
    (∑ A ∈ powersetCard (n+1) (∅ : X), f A) = 0 := by
  rw [powersetCard_eq_empty.mpr (by simp),sum_empty]

theorem exists_cons_of_ne_empty {s : X} (h : s ≠ ∅) :
    ∃ (x : Fin 14) (t : X) (m : x ∉ t), s = cons x t m := by
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp h
  exact ⟨x,s.erase x,notMem_erase _ _,by rw [cons_eq_insert,insert_erase hx]⟩

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem local6 (E : Family) (V : X) (v6 : V.card = 6) : main E V := by
  obtain ⟨i, V, ni, rfl⟩ := exists_cons_of_ne_empty (s := V) (by intro h; rw [h,card_empty] at v6;omega)
  rw [card_cons] at v6
  obtain ⟨j, V, nj, rfl⟩ := exists_cons_of_ne_empty (s := V) (by intro h; rw [h,card_empty] at v6;omega)
  rw [card_cons] at v6
  obtain ⟨k, V, nk, rfl⟩ := exists_cons_of_ne_empty (s := V) (by intro h; rw [h,card_empty] at v6;omega)
  rw [card_cons] at v6
  obtain ⟨l, V, nl, rfl⟩ := exists_cons_of_ne_empty (s := V) (by intro h; rw [h,card_empty] at v6;omega)
  rw [card_cons] at v6
  obtain ⟨m, V, nm, rfl⟩ := exists_cons_of_ne_empty (s := V) (by intro h; rw [h,card_empty] at v6;omega)
  rw [card_cons] at v6
  obtain ⟨n, V, nn, rfl⟩ := exists_cons_of_ne_empty (s := V) (by intro h; rw [h,card_empty] at v6;omega)
  rw [card_cons] at v6
  have z : V = ∅ := card_eq_zero.mp (by omega)
  subst V
  simp only [cons_eq_insert] at *
  have hij : i ≠ j := by grind
  have hik : i ≠ k := by grind
  have hil : i ≠ l := by grind
  have him : i ≠ m := by grind
  have hin : i ≠ n := by grind
  have hjk : j ≠ k := by grind
  have hjl : j ≠ l := by grind
  have hjm : j ≠ m := by grind
  have hjn : j ≠ n := by grind
  have hkl : k ≠ l := by grind
  have hkm : k ≠ m := by grind
  have hkn : k ≠ n := by grind
  have hlm : l ≠ m := by grind
  have hln : l ≠ n := by grind
  have hmn : m ≠ n := by grind
  have cert := of_decide_eq_true (c (decide ({i,j} ∈ E)) (decide ({i,k} ∈ E)) (decide ({i,l} ∈ E)) (decide ({i,m} ∈ E)) (decide ({i,n} ∈ E)) (decide ({j,k} ∈ E)) (decide ({j,l} ∈ E)) (decide ({j,m} ∈ E)) (decide ({j,n} ∈ E)) (decide ({k,l} ∈ E)) (decide ({k,m} ∈ E)) (decide ({k,n} ∈ E)) (decide ({l,m} ∈ E)) (decide ({l,n} ∈ E)) (decide ({m,n} ∈ E)))
  unfold main B cnt
  simp only [splitSum 0, emptySum 0, splitSum 1, emptySum 1, splitSum 2, emptySum 2, splitSum 3, emptySum 3, splitSum 4, emptySum 4,powersetCard_zero,sum_singleton,insert_sdiff_of_mem,insert_sdiff_of_notMem,empty_sdiff,mem_insert,notMem_empty,or_false,or_true,not_false_eq_true,hij,hik,hil,him,hin,hjk,hjl,hjm,hjn,hkl,hkm,hkn,hlm,hln,hmn,hij.symm,hik.symm,hil.symm,him.symm,hin.symm,hjk.symm,hjl.symm,hjm.symm,hjn.symm,hkl.symm,hkm.symm,hkn.symm,hlm.symm,hln.symm,hmn.symm]
  simp only [expr4,expr5,expr6,Nat.add_zero,Nat.add_assoc] at cert ⊢
  exact cert
end Kern.ZN.G14
