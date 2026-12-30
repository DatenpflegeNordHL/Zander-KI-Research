/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM22ZAlle

open Finset
namespace Kern.ZN.M22
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

noncomputable def Data.side (h : Data c P L H f) (s : S) : Orders 22 :=
  univ.filter (fun p => h.key p = s)

theorem Data.low (h : Data c P L H f) (s : S) :
    pay (h.side s) (group c (L \ H)) (v s) 23 ≤ cost s * (h.side s).card := by
  let G := h.side s
  let A := L \ H
  have two : A.card = 3 := by unfold A;rw [Diff,h.cl,h.cs]
  have rd : r s < 22 := by have := r_bounds s; omega
  have ke (p) (hp : p ∈ G) : h.key p = s := (mem_filter.mp hp).2
  have stable : Stable G 0 (r s) := fun p hp q eq =>
    mem_filter.mpr ⟨mem_univ _,h.locality (ke p hp) (fun i ri _ => eq i (.inr ri))⟩
  have short (n : ℕ) (u : n ≤ 23) (hn : r s < n ∨ (r s = n ∧ mode s ≠ 1)) :
      pay G (group c A) (v s) n = pay G (group c A) (v s) 23 := by
    refine sum_subset (range_mono u) fun i hi lo => ?_
    have z : freq G (group c A) i = 0 := by
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp a => ?_)
      have b := h.allowed (ke p hp) a (Nat.le_of_lt_succ (mem_range.mp hi))
      exact lo (mem_range.mpr (by omega))
    rw [z,mul_zero]
  by_cases a : mode s = 1
  · rw [← short (r s+1) (by omega) (by omega),← (check s).1 a]
    refine by_groups (fun p => c (cut p (r s))) fun t => ?_
    let D := G.filter (fun p => c (cut p (r s)) = t)
    change pay D _ _ _ ≤ _ * D.card
    by_cases present : D.Nonempty
    · obtain ⟨p,hp⟩ := present
      have ta : t ∈ A := by
        obtain ⟨m,e⟩ := mem_filter.mp hp
        rw [← e]
        exact (mem_group.mp (h.atA (ke p m) a)).2
      have st : Stable D 0 (r s) := by
        intro u hu q eq
        obtain ⟨uG,e⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨stable u uG q eq,by rwa [← eq _ (.inr le_rfl)]⟩
      let w' := rest (z s) 2 0 (r s) (v s)
      have bound := mark (G := D) (v := w') (w := v s) h.st sdiff_subset ta rd st
        (fun u hu => mem_treffer.mpr ⟨(mem_group.mp (h.atA (ke u (mem_filter.mp hu).1) a)).1,
          (mem_filter.mp hu).2⟩) (fun _ => min_le_left _ _)
      have b := price_bound (w := w') h.st ((erase_subset t A).trans sdiff_subset)
        (z s) 2 (r s+1) (by rw [card_erase_of_mem ta,two]) rd.le st
      unfold forced pay
      rw [sum_range_succ,Nat.add_mul,Nat.add_mul]
      exact Nat.add_le_add (bound.trans (Nat.add_le_add_left b _))
        (Nat.mul_le_mul_left _ (card_filter_le _ _))
    · rw [not_nonempty_iff_eq_empty.mp present,pay_zero]; exact Nat.zero_le _
  · rw [← short (r s) (by omega) (by omega),← (check s).2 a]
    exact price_bound h.st sdiff_subset (z s) 3 0 two rd.le stable

theorem flip_freq (G : Orders 22) (i : ℕ) (u : i ≤ 22) :
    freq (G.image rev) (group (dual c) (L \ H)) i =
    freq G (group c (L \ H)) (22-i) := by
  have inj : Function.Injective rev := Function.LeftInverse.injective rev_rev
  unfold freq
  rw [filter_image,card_image_of_injective _ inj]
  refine congrArg card (filter_congr ?_)
  intro p _
  rw [cut_rev p i u,mem_group,mem_group]
  have e : Offen (cut p (22-i))ᶜ ↔ Offen (cut p (22-i)) :=
    ⟨fun a => by simpa using a.compl,fun a => a.compl⟩
  simp only [e,dual,compl_compl]

theorem flip_pay (G : Orders 22) (w : W) :
    pay G (group c (L \ H)) (fun i => w (22-i)) 23 =
      pay (G.image rev) (group (dual c) (L \ H)) w 23 := by
  unfold pay
  rw [← sum_range_reflect (fun i => w i * freq (G.image rev) (group (dual c) (L \ H)) i)]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [flip_freq _ _ (by omega),show 22 - (23-1-i) = i by omega]
end Kern.ZN.M22
