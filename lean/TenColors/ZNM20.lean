/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM20W

open Finset
namespace Kern.ZN.M20
variable {k : ℕ} {c : Finset (Fin 20) → Fin k} {P L H A D : Finset (Fin k)} {f : Fin k}
    {q r m : ℕ} {G : Orders 20}

theorem Data.shared (h : Data c P L H f) :
    pay univ (group c (L ∩ H)) w 21 ≤ total * (univ : Orders 20).card := by
  change masse _ w ≤ _
  rw [← mass_group]
  have each (j) (hj : j ∈ L ∩ H) :
      masse (treffer c j) w ≤ hoechst 1 w [0] [20] * (univ : Orders 20).card := by
    obtain ⟨l,r⟩ := mem_inter.mp hj
    have b := masse_le 1 w (A := [0]) (B := [20]) (h.st.schmal j)
      (by simp) (by simp [l]) (by simp) (by simp [r])
    rwa [one_mul] at b
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,h.cs,← Nat.mul_assoc,narrow]

theorem Data.upper (h : Data c P L H f) :
    pay univ (group c (H \ L)) w 21 ≤ 248254055 * (univ : Orders 20).card := by
  change masse _ w ≤ _
  rw [← flip_mass,← blue]
  change pay univ _ _ 21 ≤ _
  rw [short _ (r := 14) (by decide) ?_]
  · exact price_bound h.st.spiegel sdiff_subset zB 2 0
      (by rw [Diff,inter_comm,h.ch,h.cs]) (by decide) (fun _ _ _ _ => mem_univ _)
  intro p _ i l u g
  obtain ⟨o,j⟩ := mem_group.mp g
  have b := h.cap _ o.compl j
  rw [card_compl,Fintype.card_fin,cut_size _ _ u] at b
  omega

theorem Data.start (h : Data c P L H f) : score c L H ∅ 0 univ := by
  exact h.walk (A := L \ H) (D := ∅) (G := univ) (q := 0)
      18 (by decide) (by decide) (union_empty _) (by rw [Diff,h.cl,h.cs];rfl)
      (fun _ _ _ _ => mem_univ _) (fun _ => rfl) (.inl rfl)
      (by
        intro p _ i l u
        have hi (o : Offen (cut p i)) := h.high _ o (by rwa [cut_size p i u])
        constructor
        · intro a
          exact (mem_sdiff.mp (mem_group.mp a).2).2 (hi (mem_group.mp a).1)
        intro a
        obtain ⟨o,j⟩ := mem_treffer.mp a
        have z := hi o
        rw [j] at z
        have fl := mem_sdiff.mp (h.hf.symm ▸ (mem_singleton_self f) : f ∈ P \ (L ∪ H))
        exact fl.2 (mem_union_right _ z))
      (fun _ _ _ _ _ a => notMem_empty _ (mem_group.mp a).2)

theorem Data.exclude (h : Data c P L H f) : False := by
  have b := h.start
  have pos : 0 < (univ : Orders 20).card := card_pos.mpr univ_nonempty
  have z : pay (univ : Orders 20) (group c ∅) (x 0) 21 = 0 := by simp [pay,group,freq]
  have a := h.shared
  have u := h.upper
  unfold score at b
  have init : base + charge 0 (x 0) (x 0) = base := by rfl
  rw [init,z,Nat.add_zero] at b
  have v := b.trans (Nat.add_le_add u a)
  rw [← Nat.add_mul] at v
  exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right
    (by decide : 248254055+total < base) pos)) v
end Kern.ZN.M20
