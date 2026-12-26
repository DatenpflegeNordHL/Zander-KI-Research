/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.FreshCuts

/-! Adding up the balances. Only one color can be one unit short. At the last cut three units of
guaranteed surplus suffice. -/
open Finset Reduction
namespace Gross.B
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {h : Fin n} {j t : ℕ}
  {F A : Finset (Fin k)}

theorem ausgleich {d p : Fin k → ℕ} (z : Fin k) (S : Finset (Fin k))
    (le : ∀ b, d b ≤ p b ∨ (d b ≤ p b + 1 ∧ z = b))
    (plus : ∀ b ∈ S, d b < p b) :
    (∑ b, d b) + S.card ≤ (∑ b, p b) + 1 := by
  have one (b : Fin k) (_ : b ∈ univ) :
      d b + (if b ∈ S then 1 else 0) ≤ p b + punkt z 1 b := by
    by_cases h : b ∈ S
    · have l := plus b h
      rw [ite_eq_left h]
      omega
    rw [ite_eq_right h, Nat.add_zero]
    rcases le b with l|⟨l,rfl⟩
    · exact l.trans (Nat.le_add_right _ _)
    · simpa [punkt] using l
  have s := sum_le_sum one
  simpa only [sum_add_distrib, sum_punkt, sum_boole, filter_mem_eq_inter,
    univ_inter, Nat.cast_id] using s

namespace Weg
local notation "v" => wort c X W h j
local notation:max "kosten " u:max => bedarf c (ziel X W h u) F A (wort c X W h j) u
local notation "preis" => wert F A (wort c X W h j 0)
variable (g : Weg c X W h j)
include g

theorem saldo (s : Stand c X F A) (ht : Bereich t) (S : Finset (Fin k))
    (plus : ∀ b ∈ S, kosten t b < preis b) :
    (∑ b, kosten t b) + S.card ≤ (∑ b, preis b) + 1 := by
  apply ausgleich (v t) S _ plus
  intro b
  exact (g.bilanz s ht b).imp_right fun l => ⟨l.1, l.2.1⟩

/-- If the first fresh cut does not suffice, a single color compensates at the second one. -/
theorem genug (s : Stand c X F A) :
    ∃ t, Bereich t ∧ (∑ b, kosten t b) + (if v (t+1) ∈ A ∪ namen v t then 2 else 0)
      ≤ ∑ b, preis b := by
  classical
  have no (r : ℕ) (f : Frisch v A r) : v (r+1) ∉ A ∪ namen v r :=
    fun m => (mem_union.mp m).elim f.1 f.2
  rcases g.auswahl A with ⟨t,u,ht,ft,tu,hu,fu⟩|many
  · by_cases ok : ∀ b, kosten t b ≤ preis b
    · refine ⟨t, ht, ?_⟩
      rw [ite_eq_right (no t ft), Nat.add_zero]
      exact sum_le_sum (fun b _ => ok b)
    push Not at ok
    obtain ⟨b, bad⟩ := ok
    have saving := ((g.bilanz s ht b).resolve_left (not_le.mpr bad)).2.2 ft u tu hu
    have hsum := g.saldo s hu {b} (by simpa using saving)
    rw [card_singleton] at hsum
    refine ⟨u, hu, ?_⟩
    rw [ite_eq_right (no u fu), Nat.add_zero]
    exact Nat.le_of_succ_le_succ hsum
  · have last : Bereich 120 := ⟨by decide, le_rfl⟩
    have hsum := g.saldo s last (spaet v ∩ A) (by
      intro b hb
      obtain ⟨hit, old⟩ := mem_inter.mp hb
      obtain ⟨p,hp,cp⟩ := mem_image.mp hit
      obtain ⟨lo,up⟩ := mem_Ico.mp hp
      exact g.gut_alt s old lo (Nat.le_of_lt_succ up) cp)
    refine ⟨120, last, ?_⟩
    split <;> omega
end Weg
end Gross.B
