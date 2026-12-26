/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Dreier

/-! # The local exclusion on `n` points

`LokalB n` says that no partial colouring on `n` points obeys the rules `Regeln25b`.  It passes to
more points (`LokalB.mono`), and `LokalB 25` is `Lokal25b`. -/

open Finset
namespace Kern

/-- The exclusion of the inheritable rules on `n` points.  Not proved here for any `n`. -/
def LokalB (n : ℕ) : Prop := ¬ ∃ f : Finset (Fin n) → Option (Fin 3), Regeln25b f

theorem lokalB_25 : LokalB 25 ↔ Lokal25b := Iff.rfl

/-- The exclusion passes to more points. -/
theorem LokalB.mono {m n : ℕ} (h : LokalB m) (le : m ≤ n) : LokalB n := fun ⟨_, R⟩ =>
  h ⟨_, R.einschraenken (Fin.castLEEmb le)⟩

end Kern
