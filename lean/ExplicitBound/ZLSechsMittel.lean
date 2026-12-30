/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLSechsPreis
import ExplicitBound.ZLBogenMittel
import ExplicitBound.ZLSechs

open Finset
open scoped BigOperators
namespace ZL
variable {B d k C : ℕ} {c : Finset (Fin d) → Fin k} {P L K : Finset (Fin k)}
  {U W : Finset (Fin d)} {t : Tafel} {u : Fin k → Fin d}

theorem Minimal.sechsMittel (m : Minimal B c P L) (s : Sterne c K u W)
    (k2 : K.card = 2) (arm : Karg C c L U) (su : K.image u ∪ W ⊆ U)
    (wn : W.card = t.n) (test : t.Sechser C) :
    41/1000 ≤ dicht (fremd c K W) W.card := by
  obtain ⟨tp,tc,cn,c6,ht,ok,vt,ma,mb⟩ := test
  have hw : W.card = 76000 ∨ W.card = 120000 := wn ▸ ht
  have rw' : 6 ≤ W.card := by omega
  have sp := (card_image_iff.mpr s.inj).trans (k2.trans tp.symm)
  have a : Raum C B c P L (K.image u) W t := ⟨m,arm _ su (by
    rw [card_union_of_disjoint s.dis]; omega),s.dis,sp,wn,cn,ok⟩
  have sat := a.satt (by decide : 4 ≤ 6) tc
  have ss : (𝔼 T ∈ W.powersetCard 6, voll c L (K.image u) T) ≤ (354715:ℚ) / skala :=
    sat.trans (div_le_div_of_nonneg_right (by exact_mod_cast vt) (Nat.cast_nonneg _))
  choose! F G h using fun T ht => m.sechser s k2 (T := T) ht
  have drei := a.marken c6 tc 3 (Or.inl rfl) ma (fun T ht => (h T ht).1)
  have vier := a.marken c6 tc 4 (Or.inr rfl) mb (fun T ht => (h T ht).2.1)
  have low := bogen_unten (E := fremd c K W) (filter_subset _ _) hw
  have cost := expect_le_expect (s := W.powersetCard 6) (fun T ht => (h T ht).2.2)
  simp only [expect_add_distrib,expect_const (powersetCard_nonempty.mpr rw'),← mul_expect,
    fremdmittel _ _ (by decide) rw',show Nat.choose 6 2 = 15 by decide] at cost
  unfold skala at drei vier ss
  push_cast at cost drei vier ss
  linarith only [cost,drei,vier,ss,low]

end ZL
