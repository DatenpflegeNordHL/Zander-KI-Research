/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLSatt
import ExplicitBound.ZLStufen

open Finset
open scoped BigOperators
namespace ZL
variable {B d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {W : Finset (Fin d)} {u : Fin k → Fin d}

theorem Sterne.dis (s : Sterne c H u W) : Disjoint (H.image u) W := by
  apply disjoint_left.mpr
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  exact s.aussen b hb

theorem Minimal.drei (m : Minimal B c P L) : ¬ Lage 600 c L 3 24 := by
  rintro ⟨K, v, V, k3, nv, s, arm⟩
  let S := K.image v
  have a : Rahmen B c P L S V Tafel.drei :=
    ⟨m, arm, s.dis, (card_image_iff.mpr s.inj).trans k3, nv, le_rfl, Tafel.dreiOk.1⟩
  have kl : K ⊆ L := (m.sterneTot s (Subset.refl _) (by omega)).trans sdiff_subset
  let H (X : Finset (Fin d)) := if X.card = 5 then K else tot c L (S ∪ X)
  have ex (T) (ht : T ∈ V.powersetCard 5) : ∃ X, T ⊆ X ∧ X ⊆ S ∪ T ∧ c X ∈ L \ K :=
    m.fuenfer s (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht).2 k3
  choose! F hf using ex
  have avg : (𝔼 _T ∈ V.powersetCard 5, (1:ℚ)) ≤ (985022:ℚ) / skala := by
    apply a.mittel (F := F) (H := H) (by decide : 4 ≤ 5) (by decide) Tafel.dreiOk.2
    · exact fun q hq qc => a.satt (by omega : 4 ≤ q) qc
    · intro X
      unfold H
      split
      · exact kl
      · exact sdiff_subset
    · intro X Y rx xy yv
      have := card_le_card xy
      unfold H
      split_ifs with h h'
      · exact Subset.rfl
      · exact m.sterneTot s yv (by omega)
      · omega
      · exact tot_mono (union_subset_union (Subset.refl _) xy)
    · intro X _ e
      rw [show H X = K from ite_eq_left e, k3, e]
      decide
    · exact fun X _ e => ite_eq_right e.ne'
    · exact fun T ht => ⟨(hf T ht).1,(hf T ht).2.1⟩
    · intro T ht D hd
      have eq : H T = K := ite_eq_left (mem_powersetCard.mp ht).2
      have dk := hd.1
      have size := hd.2.2
      rw [eq] at dk size
      rw [k3] at size
      rw [← eq_of_subset_of_card_le dk (by omega)]
      exact (spur_eins (F := F) (T := T) (hf T ht).2.2).ge
  rw [expect_const (powersetCard_nonempty.mpr (by omega : 5 ≤ V.card))] at avg
  norm_num [skala] at avg

end ZL
