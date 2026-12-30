/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLScharf

namespace ZL.Tafel

def rotKlein : Tafel := ⟨0, 20, 20, fun i =>
  ([1000000, 1000000, 1000000, 1000000, 989425, 326394, 487938, 154595,
    343733, 112876, 322526, 118571, 400966, 172539, 622245, 344347,
    1000000, 922515, 1000000, 1000000, 1000000] : List ℕ)[i]?.getD skala⟩

theorem rotKleinOk : rotKlein.alle 32 ∧ rotKlein.b 4 ≤ 989425 := by
  decide +kernel

def rotExtra : Tafel := ⟨0, 21, 21, fun i =>
  ([1000000, 1000000, 1000000, 1000000, 915090, 284398, 431408, 124096,
    280076, 80410, 233871, 74156, 258253, 96280, 375987, 170397,
    654913, 410318, 1000000, 1000000, 1000000, 1000000] : List ℕ)[i]?.getD skala⟩

theorem rotExtraOk : rotExtra.alle 32 ∧ rotExtra.b 4 ≤ 915090 := by
  decide +kernel

def rotGross : Tafel := ⟨0, 22, 22, fun i =>
  ([1000000, 1000000, 1000000, 1000000, 996091, 302433, 432141, 122780,
    272374, 76325, 220904, 67727, 236216, 85009, 336165, 145980,
    588455, 340264, 1000000, 1000000, 1000000, 1000000, 1000000] : List ℕ)[i]?.getD skala⟩

theorem rotGrossOk : rotGross.alle 65 ∧ rotGross.b 4 ≤ 996091 := by
  decide +kernel

def trioKlein : Tafel := ⟨3, 17, 17, fun i =>
  ([1000000, 1000000, 1000000, 1000000, 980434, 999931, 405326, 708856,
    298357, 694322, 326720, 842599, 513575, 1000000, 1000000, 1000000,
    1000000, 1000000] : List ℕ)[i]?.getD skala⟩

theorem trioKleinOk : trioKlein.alle 32 ∧ trioKlein.test 5 5 3 32 1 999931 := by
  decide +kernel

def trioGross : Tafel := ⟨3, 19, 19, fun i =>
  ([1000000, 1000000, 1000000, 1000000, 951323, 856405, 309404, 526841,
    194897, 465341, 187149, 543512, 252700, 766670, 472266, 1000000,
    1000000, 1000000, 1000000, 1000000] : List ℕ)[i]?.getD skala⟩

theorem trioGrossOk : trioGross.alle 65 ∧ trioGross.test 5 5 3 65 1 856405 := by
  decide +kernel

end ZL.Tafel
