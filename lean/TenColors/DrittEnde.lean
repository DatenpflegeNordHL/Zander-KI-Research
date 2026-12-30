/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittBaum
import SevenColors.DrittSchluss
import TenColors.Schluss8

open Finset

namespace Kern

/-- **LokalB 24.**  No colouring of the sets of 24 points obeys the inheritable local rules. -/
theorem lokalB_vierundzwanzig : LokalB 24 := Dritt.lokalB_24_von Elfer.nicht_elf

/-- The local rules fail on every larger set of points. -/
theorem lokalB_ab {n : ℕ} (h : 24 ≤ n) : LokalB n := lokalB_vierundzwanzig.mono h

theorem lokal25b : Lokal25b := lokalB_25.mp (lokalB_ab (by omega))

theorem lokal25 : Lokal25 := lokal25b.lokal25

/-- **R₇(D₆) = 28**, on the full lattice and with nonempty sets, without hypothesis. -/
theorem sieben : IsLeast (dimensionen 7 5) 28 ∧ IsLeast (dimensionen 7 6) 28 :=
  sieben_bedingt lokal25

/-- **Rₖ(D₅) = Rₖ(D₆) = 4k for k ≤ 7**, without hypothesis. -/
theorem bis_sieben (k : ℕ) (le : k ≤ 7) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  rcases (by omega : k ≤ 6 ∨ k = 7) with a | rfl
  · exact bis_sechs k a
  · exact sieben

/-- R₈ = 32 from the single case of exactly one common anchor. -/
theorem acht_aus_eins (h : Aus 8 22 4 4 1) :
    IsLeast (dimensionen 8 5) 32 ∧ IsLeast (dimensionen 8 6) 32 := by
  refine acht_bedingt lokalB_vierundzwanzig fun s => ?_
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 4 < s) with
    rfl | rfl | rfl | rfl | rfl | b
  · exact acht22_null
  · exact h
  · exact acht22_zwei
  · exact acht22_drei
  · exact acht22_vier
  · intro k c P L H _ _ l4 _ s1
    have := card_le_card (inter_subset_left : L ∩ H ⊆ L)
    omega

/-- **Reduction to P(k,4).**  The formula 4k for every k from P(k,4) for k ≥ 8 alone. -/
theorem formel_paarvier (h : ∀ q, 5 ≤ q → ∀ s, Aus (q+3) (4*q+2) 4 4 s) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel_vier lokalB_vierundzwanzig h k

end Kern
