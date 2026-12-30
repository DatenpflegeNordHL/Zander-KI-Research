/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Preis
import Mathlib.Order.Int.LeastGreatest

open Finset
namespace Kern
variable {d n k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

/-- Only the dimension is minimal. Neither optimal roles nor a ≥ b are required. -/
structure KleinsterPreisfehler (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k)) : Prop where
  ganz : Geschlossen c P L H
  hoch : 333 ≤ preisE d P L H
  minimal : ∀ n, n < d → ¬ Preisfehler n

theorem preis_dimension (e : 333 ≤ preisE d P L H) : 6 ≤ d := by
  unfold preisE at e
  omega

theorem KleinsterPreisfehler.kleiner (m : KleinsterPreisfehler c P L H)
    (lt : n < d) {j : ℕ} {g : Finset (Fin n) → Fin j} {R A B : Finset (Fin j)}
    (st : Geschlossen g R A B) : preisE n R A B < 333 :=
  lt_of_not_ge fun e => m.minimal n lt ⟨j, g, R, A, B, st, e⟩

theorem preis_intervall (m : KleinsterPreisfehler c P L H)
    {X Y : Finset (Fin d)} (xy : X ⊆ Y) (echt : X ≠ ∅ ∨ Y ≠ univ)
    (size : Y.card = X.card + n) :
    ∃ e : Fin n ↪ Fin d, (∀ i, e i ∉ X) ∧ X ∪ univ.map e = Y ∧
      (∀ x, X ⊆ x → x ⊆ Y → ∃ z : Finset (Fin n), X ∪ z.map e = x) ∧
      ∀ R A B, (Geschlossen (teil c X e) R A B ∨ Geschlossen (dual (teil c X e)) R A B) →
        preisE n R A B < 333 := by
  have lt : n < d := by
    rcases echt with bot | top
    · have hp := card_pos.mpr (ne_empty_iff_nonempty.mp bot)
      have hy := card_le_univ Y
      rw [Fintype.card_fin] at hy
      omega
    · have hy := card_lt_card (ssubset_univ_iff.mpr top)
      rw [card_univ, Fintype.card_fin] at hy
      omega
  obtain ⟨e, out, top, all⟩ := koordinaten xy size
  refine ⟨e, out, top, all, ?_⟩
  rintro R A B (st | st) <;> exact m.kleiner lt st

theorem preis_kleinster (h : Preisfehler d) :
    ∃ n ≤ d, 6 ≤ n ∧ ∃ (j : ℕ) (g : Finset (Fin n) → Fin j) (R A B : Finset (Fin j)),
      KleinsterPreisfehler g R A B ∧ (B \ A).card ≤ (A \ B).card ∧
      (∀ t ∈ R, ∃ x, g x = t) ∧
      ∀ (i : ℕ) (c' : Finset (Fin n) → Fin i) (P' L' H' : Finset (Fin i)),
        Geschlossen c' P' L' H' → preisE n P' L' H' ≤ preisE n R A B := by
  classical
  have ex : ∃ n, Preisfehler n := ⟨d, h⟩
  let n := Nat.find ex
  obtain ⟨k, c, P, L, H, st, hoch⟩ := (show Preisfehler n from Nat.find_spec ex)
  refine ⟨n, Nat.find_min' ex h, preis_dimension hoch, ?_⟩
  let werte : ℤ → Prop := fun z =>
    ∃ (j : ℕ) (g : Finset (Fin n) → Fin j) (R A B : Finset (Fin j)),
      Geschlossen g R A B ∧ preisE n R A B = z
  have bound : ∀ z, werte z → z ≤ 64 * (n : ℤ) := by
    rintro _ ⟨_, _, R, A, B, _, rfl⟩
    unfold preisE
    omega
  obtain ⟨_, ⟨j, g, R, A, B, ganz, rfl⟩, best⟩ := Int.exists_greatest_of_bdd
    ⟨_, bound⟩ ⟨_, k, c, P, L, H, st, rfl⟩
  have maxE {i : ℕ} {c' : Finset (Fin n) → Fin i} {P' L' H' : Finset (Fin i)}
      (ok : Geschlossen c' P' L' H') : preisE n P' L' H' ≤ preisE n R A B :=
    best _ ⟨i, c', P', L', H', ok, rfl⟩
  refine ⟨j, g, R, A, B, ⟨ganz, hoch.trans (maxE st), fun _ => Nat.find_min ex⟩,
    ?_, ?_, fun _ _ _ _ _ ok => maxE ok⟩
  · have mirror := maxE (show Geschlossen (dual g) R B A from ganz.dual)
    unfold preisE at mirror
    rw [union_comm B A, inter_comm B A] at mirror
    omega
  · intro t ht
    by_contra! fehlt
    have old := ganz.weniger (erase_subset t A) (erase_subset t B)
    have neu : Geschlossen g (R.erase t) (A.erase t) (B.erase t) :=
      { old with
        teilL := erase_subset_erase t ganz.teilL
        teilH := erase_subset_erase t ganz.teilH
        farben := fun x hx => mem_erase.mpr ⟨fehlt x, ganz.farben x hx⟩ }
    have rel := maxE neu
    rw [preis_listen _ neu.teilL neu.teilH, preis_listen _ ganz.teilL ganz.teilH] at rel
    have := card_erase_add_one ht
    have ha : A.card - 1 ≤ (A.erase t).card := pred_card_le_card_erase
    have hb : B.card - 1 ≤ (B.erase t).card := pred_card_le_card_erase
    omega

end Kern
