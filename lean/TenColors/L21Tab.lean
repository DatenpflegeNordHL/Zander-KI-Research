/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehr9Regel
import TenColors.L21Bits

open Finset
namespace Kern.ZN.L21.Test
open Neuner
noncomputable section
set_option maxRecDepth 100000

def Auf (m : ℕ) (X : Finset (Fin 9)) : Prop := ∀ e < 36, m.testBit e = true ↔ paar e ⊆ X

def klein (t : Nat) : Finset (Fin 9) :=
  univ.filter fun i => (kleinN / 2^(9*t) % 512).testBit i = true

theorem k5 : ∀ t < 126, (klein t).card = 5 := by decide +kernel
private theorem auf5_0 : ∀ i < 6, Auf (fuenf (0+i)) (klein (0+i)) := by unfold Auf; decide +kernel
private theorem auf5_6 : ∀ i < 6, Auf (fuenf (6+i)) (klein (6+i)) := by unfold Auf; decide +kernel
private theorem auf5_12 : ∀ i < 6, Auf (fuenf (12+i)) (klein (12+i)) := by unfold Auf; decide +kernel
private theorem auf5_18 : ∀ i < 6, Auf (fuenf (18+i)) (klein (18+i)) := by unfold Auf; decide +kernel
private theorem auf5_24 : ∀ i < 6, Auf (fuenf (24+i)) (klein (24+i)) := by unfold Auf; decide +kernel
private theorem auf5_30 : ∀ i < 6, Auf (fuenf (30+i)) (klein (30+i)) := by unfold Auf; decide +kernel
private theorem auf5_36 : ∀ i < 6, Auf (fuenf (36+i)) (klein (36+i)) := by unfold Auf; decide +kernel
private theorem auf5_42 : ∀ i < 6, Auf (fuenf (42+i)) (klein (42+i)) := by unfold Auf; decide +kernel
private theorem auf5_48 : ∀ i < 6, Auf (fuenf (48+i)) (klein (48+i)) := by unfold Auf; decide +kernel
private theorem auf5_54 : ∀ i < 6, Auf (fuenf (54+i)) (klein (54+i)) := by unfold Auf; decide +kernel
private theorem auf5_60 : ∀ i < 6, Auf (fuenf (60+i)) (klein (60+i)) := by unfold Auf; decide +kernel
private theorem auf5_66 : ∀ i < 6, Auf (fuenf (66+i)) (klein (66+i)) := by unfold Auf; decide +kernel
private theorem auf5_72 : ∀ i < 6, Auf (fuenf (72+i)) (klein (72+i)) := by unfold Auf; decide +kernel
private theorem auf5_78 : ∀ i < 6, Auf (fuenf (78+i)) (klein (78+i)) := by unfold Auf; decide +kernel
private theorem auf5_84 : ∀ i < 6, Auf (fuenf (84+i)) (klein (84+i)) := by unfold Auf; decide +kernel
private theorem auf5_90 : ∀ i < 6, Auf (fuenf (90+i)) (klein (90+i)) := by unfold Auf; decide +kernel
private theorem auf5_96 : ∀ i < 6, Auf (fuenf (96+i)) (klein (96+i)) := by unfold Auf; decide +kernel
private theorem auf5_102 : ∀ i < 6, Auf (fuenf (102+i)) (klein (102+i)) := by unfold Auf; decide +kernel
private theorem auf5_108 : ∀ i < 6, Auf (fuenf (108+i)) (klein (108+i)) := by unfold Auf; decide +kernel
private theorem auf5_114 : ∀ i < 6, Auf (fuenf (114+i)) (klein (114+i)) := by unfold Auf; decide +kernel
private theorem auf5_120 : ∀ i < 6, Auf (fuenf (120+i)) (klein (120+i)) := by unfold Auf; decide +kernel
theorem auf5 : ∀ t < 126, Auf (fuenf t) (klein t) := by
  intro t ht
  by_cases a0 : t < 6
  · have eq : t = 0+(t-0) := by omega
    rw [eq]
    exact auf5_0 (t-0) (by omega)
  by_cases a6 : t < 12
  · have eq : t = 6+(t-6) := by omega
    rw [eq]
    exact auf5_6 (t-6) (by omega)
  by_cases a12 : t < 18
  · have eq : t = 12+(t-12) := by omega
    rw [eq]
    exact auf5_12 (t-12) (by omega)
  by_cases a18 : t < 24
  · have eq : t = 18+(t-18) := by omega
    rw [eq]
    exact auf5_18 (t-18) (by omega)
  by_cases a24 : t < 30
  · have eq : t = 24+(t-24) := by omega
    rw [eq]
    exact auf5_24 (t-24) (by omega)
  by_cases a30 : t < 36
  · have eq : t = 30+(t-30) := by omega
    rw [eq]
    exact auf5_30 (t-30) (by omega)
  by_cases a36 : t < 42
  · have eq : t = 36+(t-36) := by omega
    rw [eq]
    exact auf5_36 (t-36) (by omega)
  by_cases a42 : t < 48
  · have eq : t = 42+(t-42) := by omega
    rw [eq]
    exact auf5_42 (t-42) (by omega)
  by_cases a48 : t < 54
  · have eq : t = 48+(t-48) := by omega
    rw [eq]
    exact auf5_48 (t-48) (by omega)
  by_cases a54 : t < 60
  · have eq : t = 54+(t-54) := by omega
    rw [eq]
    exact auf5_54 (t-54) (by omega)
  by_cases a60 : t < 66
  · have eq : t = 60+(t-60) := by omega
    rw [eq]
    exact auf5_60 (t-60) (by omega)
  by_cases a66 : t < 72
  · have eq : t = 66+(t-66) := by omega
    rw [eq]
    exact auf5_66 (t-66) (by omega)
  by_cases a72 : t < 78
  · have eq : t = 72+(t-72) := by omega
    rw [eq]
    exact auf5_72 (t-72) (by omega)
  by_cases a78 : t < 84
  · have eq : t = 78+(t-78) := by omega
    rw [eq]
    exact auf5_78 (t-78) (by omega)
  by_cases a84 : t < 90
  · have eq : t = 84+(t-84) := by omega
    rw [eq]
    exact auf5_84 (t-84) (by omega)
  by_cases a90 : t < 96
  · have eq : t = 90+(t-90) := by omega
    rw [eq]
    exact auf5_90 (t-90) (by omega)
  by_cases a96 : t < 102
  · have eq : t = 96+(t-96) := by omega
    rw [eq]
    exact auf5_96 (t-96) (by omega)
  by_cases a102 : t < 108
  · have eq : t = 102+(t-102) := by omega
    rw [eq]
    exact auf5_102 (t-102) (by omega)
  by_cases a108 : t < 114
  · have eq : t = 108+(t-108) := by omega
    rw [eq]
    exact auf5_108 (t-108) (by omega)
  by_cases a114 : t < 120
  · have eq : t = 114+(t-114) := by omega
    rw [eq]
    exact auf5_114 (t-114) (by omega)
  by_cases a120 : t < 126
  · have eq : t = 120+(t-120) := by omega
    rw [eq]
    exact auf5_120 (t-120) (by omega)
  omega

private theorem auf7_0 : ∀ i < 6, Auf (siebenE (0+i)) (univ \ paar (0+i)) := by unfold Auf; decide +kernel
private theorem auf7_6 : ∀ i < 6, Auf (siebenE (6+i)) (univ \ paar (6+i)) := by unfold Auf; decide +kernel
private theorem auf7_12 : ∀ i < 6, Auf (siebenE (12+i)) (univ \ paar (12+i)) := by unfold Auf; decide +kernel
private theorem auf7_18 : ∀ i < 6, Auf (siebenE (18+i)) (univ \ paar (18+i)) := by unfold Auf; decide +kernel
private theorem auf7_24 : ∀ i < 6, Auf (siebenE (24+i)) (univ \ paar (24+i)) := by unfold Auf; decide +kernel
private theorem auf7_30 : ∀ i < 6, Auf (siebenE (30+i)) (univ \ paar (30+i)) := by unfold Auf; decide +kernel
theorem auf7 : ∀ t < 36, Auf (siebenE t) (univ \ paar t) := by
  intro t ht
  by_cases a0 : t < 6
  · have eq : t = 0+(t-0) := by omega
    rw [eq]
    exact auf7_0 (t-0) (by omega)
  by_cases a6 : t < 12
  · have eq : t = 6+(t-6) := by omega
    rw [eq]
    exact auf7_6 (t-6) (by omega)
  by_cases a12 : t < 18
  · have eq : t = 12+(t-12) := by omega
    rw [eq]
    exact auf7_12 (t-12) (by omega)
  by_cases a18 : t < 24
  · have eq : t = 18+(t-18) := by omega
    rw [eq]
    exact auf7_18 (t-18) (by omega)
  by_cases a24 : t < 30
  · have eq : t = 24+(t-24) := by omega
    rw [eq]
    exact auf7_24 (t-24) (by omega)
  by_cases a30 : t < 36
  · have eq : t = 30+(t-30) := by omega
    rw [eq]
    exact auf7_30 (t-30) (by omega)
  omega

private theorem kreuz_ok_0 : ∀ i < 6, ∀ e < 36, (kreuz (0+i)).testBit e = true → ¬ paar e ⊆ menge (0+i) ∧ (menge (0+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_6 : ∀ i < 6, ∀ e < 36, (kreuz (6+i)).testBit e = true → ¬ paar e ⊆ menge (6+i) ∧ (menge (6+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_12 : ∀ i < 6, ∀ e < 36, (kreuz (12+i)).testBit e = true → ¬ paar e ⊆ menge (12+i) ∧ (menge (12+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_18 : ∀ i < 6, ∀ e < 36, (kreuz (18+i)).testBit e = true → ¬ paar e ⊆ menge (18+i) ∧ (menge (18+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_24 : ∀ i < 6, ∀ e < 36, (kreuz (24+i)).testBit e = true → ¬ paar e ⊆ menge (24+i) ∧ (menge (24+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_30 : ∀ i < 6, ∀ e < 36, (kreuz (30+i)).testBit e = true → ¬ paar e ⊆ menge (30+i) ∧ (menge (30+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_36 : ∀ i < 6, ∀ e < 36, (kreuz (36+i)).testBit e = true → ¬ paar e ⊆ menge (36+i) ∧ (menge (36+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_42 : ∀ i < 6, ∀ e < 36, (kreuz (42+i)).testBit e = true → ¬ paar e ⊆ menge (42+i) ∧ (menge (42+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_48 : ∀ i < 6, ∀ e < 36, (kreuz (48+i)).testBit e = true → ¬ paar e ⊆ menge (48+i) ∧ (menge (48+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_54 : ∀ i < 6, ∀ e < 36, (kreuz (54+i)).testBit e = true → ¬ paar e ⊆ menge (54+i) ∧ (menge (54+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_60 : ∀ i < 6, ∀ e < 36, (kreuz (60+i)).testBit e = true → ¬ paar e ⊆ menge (60+i) ∧ (menge (60+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_66 : ∀ i < 6, ∀ e < 36, (kreuz (66+i)).testBit e = true → ¬ paar e ⊆ menge (66+i) ∧ (menge (66+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_72 : ∀ i < 6, ∀ e < 36, (kreuz (72+i)).testBit e = true → ¬ paar e ⊆ menge (72+i) ∧ (menge (72+i) ∪ paar e).card = 7 := by decide +kernel
private theorem kreuz_ok_78 : ∀ i < 6, ∀ e < 36, (kreuz (78+i)).testBit e = true → ¬ paar e ⊆ menge (78+i) ∧ (menge (78+i) ∪ paar e).card = 7 := by decide +kernel
theorem kreuz_ok : ∀ t < 84, ∀ e < 36, (kreuz t).testBit e = true → ¬ paar e ⊆ menge t ∧ (menge t ∪ paar e).card = 7 := by
  intro t ht
  by_cases a0 : t < 6
  · have eq : t = 0+(t-0) := by omega
    rw [eq]
    exact kreuz_ok_0 (t-0) (by omega)
  by_cases a6 : t < 12
  · have eq : t = 6+(t-6) := by omega
    rw [eq]
    exact kreuz_ok_6 (t-6) (by omega)
  by_cases a12 : t < 18
  · have eq : t = 12+(t-12) := by omega
    rw [eq]
    exact kreuz_ok_12 (t-12) (by omega)
  by_cases a18 : t < 24
  · have eq : t = 18+(t-18) := by omega
    rw [eq]
    exact kreuz_ok_18 (t-18) (by omega)
  by_cases a24 : t < 30
  · have eq : t = 24+(t-24) := by omega
    rw [eq]
    exact kreuz_ok_24 (t-24) (by omega)
  by_cases a30 : t < 36
  · have eq : t = 30+(t-30) := by omega
    rw [eq]
    exact kreuz_ok_30 (t-30) (by omega)
  by_cases a36 : t < 42
  · have eq : t = 36+(t-36) := by omega
    rw [eq]
    exact kreuz_ok_36 (t-36) (by omega)
  by_cases a42 : t < 48
  · have eq : t = 42+(t-42) := by omega
    rw [eq]
    exact kreuz_ok_42 (t-42) (by omega)
  by_cases a48 : t < 54
  · have eq : t = 48+(t-48) := by omega
    rw [eq]
    exact kreuz_ok_48 (t-48) (by omega)
  by_cases a54 : t < 60
  · have eq : t = 54+(t-54) := by omega
    rw [eq]
    exact kreuz_ok_54 (t-54) (by omega)
  by_cases a60 : t < 66
  · have eq : t = 60+(t-60) := by omega
    rw [eq]
    exact kreuz_ok_60 (t-60) (by omega)
  by_cases a66 : t < 72
  · have eq : t = 66+(t-66) := by omega
    rw [eq]
    exact kreuz_ok_66 (t-66) (by omega)
  by_cases a72 : t < 78
  · have eq : t = 72+(t-72) := by omega
    rw [eq]
    exact kreuz_ok_72 (t-72) (by omega)
  by_cases a78 : t < 84
  · have eq : t = 78+(t-78) := by omega
    rw [eq]
    exact kreuz_ok_78 (t-78) (by omega)
  omega
