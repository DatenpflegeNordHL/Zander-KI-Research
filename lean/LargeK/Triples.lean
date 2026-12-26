/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Cut

/-! Every color with three hits that is not removed hits the last position before the cut.
So only one color can be one unit short. -/
open Finset Reduction
namespace Gross.B
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {h : Fin n} {j t : ℕ}
  {F A : Finset (Fin k)}

def Frisch (w : ℕ → Fin k) (A : Finset (Fin k)) (t : ℕ) :=
  w (t+1) ∉ A ∧ w (t+1) ∉ namen w t

theorem vier_auswahl {s : Finset ℕ} (h : 4 ≤ s.card) :
    ∃ a ∈ s, ∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s, a < p ∧ p < q ∧ q < r := by
  obtain ⟨t, sub, h⟩ := exists_subset_card_eq h
  have mem := fun x => sub (orderEmbOfFin_mem t h x)
  have st := (t.orderEmbOfFin h).strictMono
  exact ⟨_, mem 0, _, mem 1, _, mem 2, _, mem 3, st (by decide), st (by decide), st (by decide)⟩

namespace Weg
local notation "w" => wort c X W h j
local notation "Y" => ziel X W h t
variable (g : Weg c X W h j)
include g

theorem zuletzt {p r : ℕ} {b : Fin k} (ht : Bereich t) (live : Lebt c Y b)
    (hp : p ∈ treffer w (t+1) b) (hr : r ∈ treffer w (t+1) b)
    (pr : p+2 ≤ r) : j < p ∧ r = t := by
  obtain ⟨⟨_, _⟩, cp⟩ := trifft.mp hp
  obtain ⟨⟨_, rt⟩, cr⟩ := trifft.mp hr
  have := index j p
  have := index j r
  have eng := g.sperre ht (by omega) (by omega) cp cr (by omega) live
  have lo := ht.1
  have hi := g.j14
  unfold Eng at eng
  have jp : j < p := by omega
  rw [index_oben jp, index_oben (show j < r by omega)] at eng
  exact ⟨jp, by omega⟩

theorem hoechstens_drei {b : Fin k} (ht : Bereich t) (live : Lebt c Y b) :
    (treffer w (t+1) b).card ≤ 3 := by
  by_contra! h
  obtain ⟨a, ha, p, _, q, hq, r, hr, ap, pq, qr⟩ := vier_auswahl h
  have := (g.zuletzt ht live ha hq (by omega)).2
  have := (trifft.mp hr).1.2
  omega

/-- Suppose two hits are two positions apart and the second one is the last before t. Then this pair
removes the color at every later cut, and a further hit of the word would have to follow at once. -/
theorem danach {b : Fin k} (ht : Bereich t) (live : Lebt c Y b)
    (drei_treffer : 3 ≤ (treffer w (t+1) b).card) :
    w t = b ∧ (Frisch w A t → ∀ u, t < u → Bereich u →
      ¬ Lebt c (ziel X W h u) b ∧ (treffer w (u+1) b).card ≤ 3) := by
  obtain ⟨p, hp, q, _, r, hr, pq, qr⟩ := drei drei_treffer
  obtain ⟨jp, rfl⟩ := g.zuletzt ht live hp hr (by omega)
  have cp := (trifft.mp hp).2
  have cr := (trifft.mp hr).2
  refine ⟨cr, ?_⟩
  intro frisch u ru hu
  have jr : j < r := by omega
  have pr : idx j p < idx j r := by rw [index_oben jp, index_oben jr]; omega
  constructor
  · intro l
    have e := (g.sperre hu (by omega) ru.le cp cr pr l).2
    rw [index_oben jp, index_oben jr] at e
    omega
  · refine (card_le_card ?_).trans (g.hoechstens_drei ht live)
    intro l hl
    obtain ⟨⟨pl, lu⟩, cl⟩ := trifft.mp hl
    refine trifft.mpr ⟨⟨pl, ?_⟩, cl⟩
    by_contra! late
    have ne : l ≠ r+1 := by
      intro eq
      subst l
      exact frisch.2 (name.mpr ⟨r, le_rfl, cr.trans cl.symm⟩)
    have jl : j < l := by omega
    have rl : idx j r < idx j l := by rw [index_oben jr, index_oben jl]; omega
    have := hu.2
    have e := (g.luecke (by omega) (by omega) (by omega) cp cr cl pr rl).2
    rw [index_oben jp, index_oben jr, index_oben jl] at e
    omega

/-- Above the doubled index an old color has only one hit among the positions from two on. -/
theorem einmal {p : ℕ} {b : Fin k} (zeug : ∃ L ⊆ X, c L = b)
    (pp : 16 ≤ p) (pm : p ≤ 120) (cp : w p = b) :
    (treffer w 121 b).card ≤ 1 := by
  have := g.j14
  have jp : j < p := by omega
  have unique (q) (hq : q ∈ treffer w 121 b) : q = p := by
    obtain ⟨⟨lq, uq⟩, cq⟩ := trifft.mp hq
    have := index j q
    rcases lt_trichotomy q p with lt|eq|gt
    · have le := index_mono j lt
      have ne : idx j q ≠ idx j p := by
        intro e
        have := (index_gleich lt e).2
        omega
      have e := (g.paar_alt zeug lt (by omega) cq cp (by omega) (by omega)).1
      rw [index_oben jp] at e
      omega
    · exact eq
    · have jq : j < q := by omega
      have e := (g.paar_alt zeug gt (by omega) cp cq
        (by rw [index_oben jp]; omega) (by rw [index_oben jp, index_oben jq]; omega)).1
      rw [index_oben jq] at e
      omega
  exact card_le_one.mpr fun q hq r hr => (unique q hq).trans (unique r hr).symm

end Weg
end Gross.B
