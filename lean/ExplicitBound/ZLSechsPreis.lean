/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLSechsTafeln
import ExplicitBound.ZLMarken

open Finset
open scoped BigOperators
namespace ZL
variable {B d k C l : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {W S : Finset (Fin d)} {t : Tafel} {F : Finset (Fin d) → Finset (Finset (Fin d))}

theorem Raum.marken (a : Raum C B c P L S W t) (cc : C ≤ 600) (rc : 6 ≤ t.cap)
    (i : ℕ) (hi : i=3 ∨ i=4)
    (test : t.test i 6 3 3000 (Nat.choose 6 i) l)
    (n : ∀ T ∈ W.powersetCard 6, Nutzbar c L S T i (F T)) :
    (𝔼 T ∈ W.powersetCard 6, ueber (F T)) ≤ (l:ℚ) / skala := by
  have i6 : 5 ≤ Nat.choose 6 i := by rcases hi with rfl|rfl <;> decide
  have ic := i6.trans (Nat.choose_le_choose i rc)
  apply t.auswertung (H := fun X => tot c L (S ∪ X))
    (f := fun T b => ((fach c (F T) b).card : ℚ)) (by omega : 2 ≤ i)
    (by omega : i ≤ 6) rc a.cn a.wn ic test
  · refine ⟨fun _ => sdiff_subset, fun _ xy _ => tot_mono (union_subset_union (Subset.refl _) xy),
      fun _ _ _ => by unfold w; positivity, ?_⟩
    intro X xw rx b hb
    have h := a.m.schatten (F := F) hb (by omega : i ≤ 6) rx (fun T ht =>
      (n T (mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans xw,
        (mem_powersetCard.mp ht).2⟩)).toWahl)
    have hc : (5:ℚ) ≤ X.card.choose i := by exact_mod_cast i6.trans (Nat.choose_le_choose i rx)
    unfold w
    rw [min_eq_right ((div_le_iff₀ (by linarith : 0 < (X.card.choose i : ℚ))).mpr (by rw [one_mul]; exact hc))]
    exact h.trans (le_of_eq (by ring))
  · exact fun T ht _ er => a.m.streichen (n T ht) er
  · exact fun _ xw _ => a.halbe xw (by omega)
  · exact fun _ _ qc => a.ausfaelle 3 qc (a.satt (by omega) qc) (fun _ _ _ => rfl)
  · have h := a.m.markenEnde (by omega : 2 ≤ i) (by omega)
      (rc.trans (a.cn.trans a.wn.ge)) n (a.arm.trans (Nat.mul_le_mul_right _ cc))
    rw [card_union_of_disjoint a.dis, a.sp, a.wn, Nat.cast_add] at h
    exact h
end ZL
