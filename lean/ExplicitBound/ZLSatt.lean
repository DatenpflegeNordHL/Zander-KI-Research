/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLSpur

open Finset
open scoped BigOperators
namespace ZL
variable {B d k i : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {S W : Finset (Fin d)} {t : Tafel}

theorem spur_eins {F : Finset (Fin d) → Finset (Fin d)} {T : Finset (Fin d)}
    {A : Finset (Fin k)} (hit : c (F T) ∈ A) :
    (∑ b ∈ A, spur c F T b) = 1 := by simp [spur, hit]

theorem Rahmen.satt (a : Rahmen B c P L S W t) (ii : 4 ≤ i) (ic : i ≤ t.cap) :
    Satz c L S W t i := by
  induction h : t.cap - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    have ok : t.zeile i := List.all_eq_true.mp a.ok i (List.mem_range.mpr (by omega))
    simp only [Tafel.zeile, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with (small|big)|⟨lt,test⟩
    · omega
    · apply expect_le (powersetCard_nonempty.mpr (ic.trans (a.cn.trans a.wn.ge)))
      intro X _
      have le : (1:ℚ) ≤ (t.b i : ℚ) / skala := by
        rw [le_div_iff₀ (by exact_mod_cast (by decide : 0 < skala) : (0:ℚ) < skala), one_mul]
        exact_mod_cast big
      apply le_trans _ le
      unfold voll
      split <;> norm_num
    · have sat (q : ℕ) (iq : i < q) (qc : q ≤ t.cap) : Satz c L S W t q :=
        ih (t.cap-q) (by omega) (by omega) qc rfl
      apply a.mittel (H := fun X => tot c L (S ∪ X)) (F := fun T => S ∪ T)
        ii lt test sat (fun _ => sdiff_subset)
        (fun _ xy _ => tot_mono (union_subset_union (Subset.refl _) xy))
        (fun _ xw card => a.halbe xw (by omega)) (fun _ _ _ => rfl)
        (fun _ _ => ⟨subset_union_right, Subset.rfl⟩)
      intro T ht D hd
      obtain ⟨tw, e⟩ := mem_powersetCard.mp ht
      have size := card_union_of_disjoint (a.dis.mono_right tw)
      rw [a.sp, e] at size
      unfold voll
      split_ifs with top
      · have eq : tot c L (S ∪ T) = D := by
          apply eq_of_subset_of_card_le hd.1
          have le := hd.2.2
          dsimp at le
          rw [size] at top
          rw [← top, max_self] at le
          exact le
        have hit : c (S ∪ T) ∈ L \ D := by
          rw [← eq]
          refine mem_sdiff.mpr ⟨a.m.gesaettigt (card_pos.mp (by omega)) top, ?_⟩
          exact fun h => (mem_tot.mp h).2 _ (Subset.refl _) rfl
        exact (spur_eins (F := fun T => S ∪ T) (T := T) hit).ge
      · apply sum_nonneg
        intro b _
        unfold spur
        split <;> norm_num

end ZL
