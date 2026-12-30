/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKurztafeln

open Finset
open scoped BigOperators
namespace ZL
variable {B d k C a n : ℕ} {c : Finset (Fin d) → Fin k} {P L K : Finset (Fin k)}
  {V U : Finset (Fin d)} {v : Fin k → Fin d} {t : Tafel}

def Dach (a C : ℕ) (c : Finset (Fin d) → Fin k) (U : Finset (Fin d)) : Prop :=
  ∀ (K : Finset (Fin k)) (v : Fin k → Fin d) (V : Finset (Fin d)),
    K.card = a → Sterne c K v V → K.image v ∪ V ⊆ U → V.card ≤ C

theorem Minimal.trio (m : Minimal B c P L) (arm : Karg C c L U)
    (tp : t.p = 3) (tn : 15 ≤ t.n) (tc : t.cap = t.n)
    (ok : t.alle C) (test : t.test 5 5 3 C 1 a) (lt : a < skala) :
    Dach 3 (t.n - 1) c U := by
  intro K v W k3 sw sub
  by_contra fail
  obtain ⟨V,vw,nv⟩ := exists_subset_card_eq (show t.n ≤ W.card by omega)
  have s : Sterne c K v V :=
    ⟨sw.inj, fun x hx q => sw.aussen x hx (vw q), fun x hx y hy => sw.farbe x hx y (vw hy)⟩
  let S := K.image v
  have sp : S.card = t.p := (card_image_iff.mpr s.inj).trans (k3.trans tp.symm)
  have su : S ∪ V ⊆ U := (union_subset_union (Subset.refl _) vw).trans sub
  have ra : Raum C B c P L S V t :=
    ⟨m, arm _ su (by rw [card_union_of_disjoint s.dis, sp, nv]; omega), s.dis, sp, nv, tc.le, ok⟩
  have kl : K ⊆ L := (m.sterneTot s (Subset.refl _) (by omega)).trans sdiff_subset
  let H (X : Finset (Fin d)) := if X.card = 5 then K else tot c L (S ∪ X)
  have ex (T) (ht : T ∈ V.powersetCard 5) : ∃ X, T ⊆ X ∧ X ⊆ S ∪ T ∧ c X ∈ L \ K :=
    m.fuenfer s (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht).2 k3
  choose! F hf using ex
  have avg : (𝔼 _T ∈ V.powersetCard 5, (1:ℚ)) ≤ (a:ℚ) / skala := by
    apply ra.mittel (F := F) (H := H) (by decide : 4 ≤ 5) (by omega) test
    · exact fun q hq qc => ra.satt (by omega : 4 ≤ q) qc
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
      omega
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

  have h : (0:ℚ) < skala := by exact_mod_cast (by decide : 0 < skala)
  rw [le_div_iff₀ h, one_mul] at avg
  exact lt.not_ge (by exact_mod_cast avg)

theorem Minimal.drei_klein (m : Minimal B c P L) (arm : Karg 32 c L U) : Dach 3 16 c U :=
  m.trio (t := Tafel.trioKlein) arm rfl (by decide) rfl Tafel.trioKleinOk.1 Tafel.trioKleinOk.2
    (by decide)

theorem Minimal.drei_gross (m : Minimal B c P L) (arm : Karg 65 c L U) : Dach 3 18 c U :=
  m.trio (t := Tafel.trioGross) arm rfl (by decide) rfl Tafel.trioGrossOk.1 Tafel.trioGrossOk.2
    (by decide)

end ZL
