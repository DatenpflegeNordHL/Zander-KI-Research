/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNEnden
import TenColors.ZNZahlen

open Finset
namespace Kern.ZN

theorem flip_mass {k d : ℕ} (c : Finset (Fin d) → Fin k) (S : Finset (Fin k)) (w : W) :
    masse (group (dual c) S) (fun i => w (d-i)) = masse (group c S) w := by
  have fr : ∀ r ≤ d, freq univ (group (dual c) S) r = freq univ (group c S) (d - r) := by
    intro r hr
    have h1 := uniform (group (dual c) S) hr
    have h2 := uniform (group c S) (show d - r ≤ d by omega)
    rw [Nat.choose_symm hr] at h2
    have h3 : ((group (dual c) S).filter fun X => X.card = r).card =
        ((group c S).filter fun X => X.card = d - r).card := by
      refine card_bij' (fun x _ => xᶜ) (fun x _ => xᶜ) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨h, e⟩ := mem_filter.mp hx
        obtain ⟨o, h⟩ := mem_group.mp h
        exact mem_filter.mpr ⟨mem_group.mpr ⟨o.compl, h⟩, by
          rw [card_compl, Fintype.card_fin, e]⟩
      · intro x hx
        obtain ⟨h, e⟩ := mem_filter.mp hx
        obtain ⟨o, h⟩ := mem_group.mp h
        refine mem_filter.mpr ⟨mem_group.mpr ⟨o.compl, ?_⟩, ?_⟩
        · change c xᶜᶜ ∈ S; rwa [compl_compl]
        · rw [card_compl, Fintype.card_fin, e]; omega
      · intro x _; exact compl_compl x
      · intro x _; exact compl_compl x
    rw [h3, ← h2] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hr) h1
  unfold masse
  rw [← sum_range_reflect (fun r => w r * freq univ (group c S) r)]
  refine sum_congr rfl fun r hr => ?_
  have rd : r ≤ d := by have := mem_range.mp hr; omega
  rw [show d + 1 - 1 - r = d - r by omega, fr r rd]

variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem three (h : Eins8 c P L H) : (L \ H).card = 3 := by
  have := card_sdiff_add_card_inter L H
  rw [h.l4, h.s1] at this
  omega

theorem cut19 (h : Eins8 c P L H) (hT : L ∩ H = {t}) (G : Orders 22) (w : W) :
    pay G (group c (L \ H)) w 20 = pay G (group c (L \ H)) w 19 := by
  have hz : freq G (group c (L \ H)) 19 = 0 := by
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ hit => ?_)
    obtain ⟨hl,hh⟩ := mem_sdiff.mp (mem_group.mp hit).2
    exact rand h hT (cut_size p 19 (by decide)) hl
      (fun e => hh (e.symm ▸ (Eins8.t_mem hT).2))
  unfold pay
  rw [sum_range_succ, hz, mul_zero, add_zero]

theorem truncate (M : Fam 22) (w : W)
    (out : ∀ i : Fin 23, 20 ≤ i.val → w i = 0) : pay univ M w 20 = masse M w := by
  refine sum_subset (range_mono (by decide : 20 ≤ 22+1)) fun i hi outi => ?_
  have h := out ⟨i,mem_range.mp hi⟩ (Nat.le_of_not_gt (mt mem_range.mpr outi))
  exact congrArg (· * freq univ M i) h |>.trans (zero_mul _)

theorem upper (h : Eins8 c P L H) (hT : L ∩ H = {t}) :
    pay univ (group c (H \ L)) w1 20 ≤ 3284729 * (univ : Orders 22).card := by
  have wu0 : ∀ i : Fin 23, 20 ≤ i.val → wu i = 0 := by decide +kernel
  rw [truncate _ _ w_zero, ← flip_mass, ← truncate _ (fun i => w1 (22-i)) wu0,
    cut19 h.spiegel ((inter_comm _ _).trans hT)]
  have b := price_bound (G := univ) (w := wu) h.spiegel.st sdiff_subset z2 3 0 (three h.spiegel)
    (by decide : 19 ≤ 22) (fun _ _ q _ => mem_univ q)
  rw [tab2] at b
  exact b

theorem shared (h : Eins8 c P L H) (hT : L ∩ H = {t}) :
    pay univ (treffer c t) w1 20 ≤ 9114 * (univ : Orders 22).card := by
  obtain ⟨l,r⟩ := Eins8.t_mem hT
  have b := masse_le 1 w1 (A := [0]) (B := [22]) (h.st.schmal t)
    (by simp) (by simp [l]) (by simp) (by simp [r])
  rw [one_mul, both] at b
  rwa [truncate _ _ w_zero]
end Kern.ZN
