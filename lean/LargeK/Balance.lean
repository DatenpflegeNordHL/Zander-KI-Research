/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Triples

/-! The balance of each color in single units. The surcharge at the new set is taken into account
only when the balances are added up. -/
open Finset Reduction
namespace Gross.B
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {h : Fin n} {j t : ℕ}
  {F A : Finset (Fin k)} {w : ℕ → Fin k} {b : Fin k} {Y : Cube n}

noncomputable def bedarf (c : Cube n → Fin k) (Y : Cube n) (F A : Finset (Fin k))
    (w : ℕ → Fin k) (t : ℕ) (b : Fin k) :=
  last w (t+1) b + grund (F \ namen w t) (altNeu c Y A (namen w t)) b

theorem fehlt (miss : b ∉ namen w t) :
    bedarf c Y F A w t b ≤ wert F A (w 0) b := by
  have ne : b ≠ w 0 := fun h => miss (name.mpr ⟨0, by omega, h.symm⟩)
  have he : treffer w (t+1) b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨⟨_, pt⟩, cp⟩ := trifft.mp hp
    exact miss (name.mpr ⟨p, by omega, cp⟩)
  simp [bedarf, last, he, wert, grund, punkt, ne, miss]
  split
  · rename_i h
    rw [ite_eq_left ((altNeu_iff.mp h).1.resolve_right miss)]
  · exact Nat.zero_le _

theorem gestrichen (hit : b ∈ namen w t) (dead : ¬ Lebt c Y b) :
    bedarf c Y F A w t b = (treffer w (t+1) b).card + punkt (w 0) 2 b := by
  simp [bedarf, last, grund, altNeu_iff, hit, dead]

theorem bleibt (hit : b ∈ namen w t) (live : Lebt c Y b) :
    bedarf c Y F A w t b = (treffer w (t+1) b).card + punkt (w 0) 2 b + 2 := by
  simp [bedarf, last, grund, altNeu_iff, hit, live]

theorem wert_alt (s : Stand c X F A) (ha : b ∈ A) :
    wert F A (w 0) b = 2 + punkt (w 0) 2 b := by
  have nf : b ∉ F := fun hf => disjoint_left.mp s.fremd hf ha
  by_cases e : b = w 0
  · subst b
    simp [wert, grund, nf, ha]
  · simp [wert, grund, nf, ha, punkt, e]

theorem wert_neu (s : Stand c X F A) (hf : b ∈ F) :
    wert F A (w 0) b = 4 := by
  have na := disjoint_left.mp s.fremd hf
  by_cases e : b = w 0
  · subst b
    simp [wert, grund, hf, na, punkt]
  · simp [wert, grund, hf, na, punkt, e]

theorem unter (s : Stand c X F A) (ha : b ∈ A) : ∃ L ⊆ X, c L = b := by
  obtain ⟨L, lx, cl⟩ := s.zeuge b ha
  exact ⟨L, lx.1, cl⟩

namespace Weg
local notation "v" => wort c X W h j
local notation:max "kosten " u:max => bedarf c (ziel X W h u) F A (wort c X W h j) u
local notation "preis" => wert F A (wort c X W h j 0)
variable (g : Weg c X W h j)
include g

theorem bilanz (s : Stand c X F A) (ht : Bereich t) (b : Fin k) :
    kosten t b ≤ preis b ∨
    (kosten t b ≤ preis b + 1 ∧ v t = b ∧
      (Frisch v A t → ∀ u, t < u → Bereich u → kosten u b < preis b)) := by
  by_cases hit : b ∈ namen v t
  swap
  · exact Or.inl (fehlt hit)
  obtain ⟨p, pt, cp⟩ := name.mp hit
  have mem : b ∈ F ∪ A := cp ▸ alle (j := j) (h := h) (W := W) s p
  have top : t+1 ≤ 122 := Nat.succ_le_succ (ht.2.trans (by decide))
  by_cases z : b ∈ A ∨ b = v 0
  · left
    have ze : ∃ L ⊆ X, c L = b := by
      rcases z with ha|e
      · exact unter s ha
      · exact ⟨X, Subset.refl _, g.start.symm.trans e.symm⟩
    have room : 2 + punkt (v 0) 2 b ≤ preis b := by
      rcases mem_union.mp mem with hf|ha
      · rw [wert_neu s hf]
        unfold punkt
        split <;> omega
      · rw [wert_alt s ha]
    by_cases live : Lebt c (ziel X W h t) b
    · rw [bleibt hit live, g.sperre_alt ht ze live]
      omega
    · rw [gestrichen hit live]
      exact (Nat.add_le_add_right (g.alt top ze) _).trans room
  push Not at z
  have hf := (mem_union.mp mem).resolve_right z.1
  have price := wert_neu (w := v) s hf
  have init : punkt (v 0) 2 b = 0 := ite_eq_right z.2
  by_cases live : Lebt c (ziel X W h t) b
  swap
  · left
    rw [gestrichen hit live, init, price, Nat.add_zero]
    exact g.vier top b
  rw [bleibt hit live, init, price]
  by_cases ok : (treffer v (t+1) b).card ≤ 2
  · exact Or.inl (by omega)
  obtain ⟨eq, future⟩ := g.danach (A := A) ht live (by omega : 3 ≤ (treffer v (t+1) b).card)
  have bound := g.hoechstens_drei ht live
  refine Or.inr ⟨by omega, eq, ?_⟩
  intro fresh u tu hu
  obtain ⟨dead, le⟩ := future fresh u tu hu
  have hit' : b ∈ namen v u := name.mpr ⟨p, by omega, cp⟩
  rw [gestrichen hit' dead, init]
  omega

theorem gut_alt (s : Stand c X F A) (ha : b ∈ A) {p : ℕ} (pp : 16 ≤ p)
    (pm : p ≤ 120) (cp : v p = b) : kosten 120 b < preis b := by
  have ze := unter s ha
  have hit : b ∈ namen v 120 := name.mpr ⟨p, pm, cp⟩
  have dead : ¬ Lebt c (ziel X W h 120) b := by
    intro live
    have zero := g.sperre_alt (t := 120) ⟨by decide, le_rfl⟩ ze live
    have pos : 0 < (treffer v 121 b).card :=
      card_pos.mpr ⟨p, trifft.mpr ⟨⟨by omega, by omega⟩, cp⟩⟩
    exact (Nat.ne_of_gt pos) zero
  rw [gestrichen hit dead, wert_alt s ha]
  exact Nat.add_lt_add_right (Nat.lt_succ_of_le (g.einmal ze pp pm cp)) _
end Weg
end Gross.B
