/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12Graph

open Finset
namespace Kern.ZN.Z12
abbrev O := Equiv.Perm (Fin 12)
abbrev D : Orders 12 := univ

theorem count {E B : F} (two : ∀ e ∈ E, e.card = 2) (nine : ∀ Y ∈ B, Y.card = 9)
    (small : B.card ≤ 40) :
    7920 * freq (D.filter fun p => cut p 9 ∈ B) E 2 ≤ 74 * D.card + 2178 * freq D E 2 := by
  let G := D.filter fun p => cut p 9 ∈ B
  have st : Stable G 0 9 := by
    intro p hp q eq
    exact mem_filter.mpr ⟨mem_univ _,by rw [← eq _ (.inr le_rfl)]; exact (mem_filter.mp hp).2⟩
  have band_eq (p : O) : (band (cut p 0) (cut p 9) 2).filter (fun e => e ∈ E) =
      E.filter (fun e => e ⊆ cut p 9) := by
    ext e
    simp only [mem_filter,mem_band,cut_zero,empty_subset,true_and]
    exact ⟨fun a => ⟨a.2,a.1.1⟩,fun a => ⟨⟨a.2,two e a.1⟩,a.1⟩⟩
  have req := band_count (k := 2) E (by decide) (by decide) (by decide) st
  simp_rw [band_eq] at req
  rw [count_swap G E (fun p e => e ⊆ cut p 9),show Nat.choose (9-0) (2-0) = 36 by decide] at req
  have eq (e : X) : 220 * (G.filter (fun p => e ⊆ cut p 9)).card =
      (B.filter (fun Y => e ⊆ Y)).card * D.card := by
    let A := B.filter (fun Y => e ⊆ Y)
    have z := uniform A (k := 9) (by decide)
    have a : A.filter (fun X => X.card = 9) = A :=
      filter_eq_self.mpr fun Y h => nine Y (mem_filter.mp h).1
    have b : freq D A 9 = (G.filter (fun p => e ⊆ cut p 9)).card := by
      unfold freq
      congr 1
      ext p
      simp only [A,G,mem_filter,and_assoc]
    rw [show Nat.choose 12 9 = 220 by decide,a] at z
    rwa [← b]
  have z := uniform E (k := 2) (by decide)
  rw [show Nat.choose 12 2 = 66 by decide,filter_eq_self.mpr two] at z
  have g : (∑ e ∈ E, (B.filter fun Y => e ⊆ Y).card) ≤ 33*E.card+74 := by
    rw [count_swap E B (fun e Y => e ⊆ Y)]
    exact graph two nine small
  have u := Nat.mul_le_mul_right D.card g
  rw [sum_mul,Nat.add_mul,Nat.mul_assoc,← z] at u
  change 7920 * freq G E 2 ≤ _
  rw [show 7920 = 220*36 by decide,Nat.mul_assoc,req,mul_sum]
  simp_rw [eq]
  rw [Nat.add_comm,show 2178 = 33*66 by decide,Nat.mul_assoc]
  exact u
end Kern.ZN.Z12
