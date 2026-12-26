/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Balance

/-! If there are no two fresh cut positions, then the positions 16 to 120 already carry enough old
colors for the last cut. -/
open Finset Reduction
namespace Gross.B
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {h : Fin n} {j : ℕ}
  {A : Finset (Fin k)} {w : ℕ → Fin k}

def spaet (w : ℕ → Fin k) := (Ico 16 121).image w

private theorem erst {b : Fin k} (hb : b ∈ spaet w \ (A ∪ namen w 21)) :
    ∃ t, Bereich t ∧ Frisch w A t ∧ w (t+1) = b := by
  classical
  obtain ⟨hit, out⟩ := mem_sdiff.mp hb
  obtain ⟨i, hi, ci⟩ := mem_image.mp hit
  have ex : ∃ p, w p = b := ⟨i, ci⟩
  let p := Nat.find ex
  have cp : w p = b := Nat.find_spec ex
  have pi : p ≤ i := Nat.find_min' ex ci
  have en := (mem_Ico.mp hi).2
  have lo : 21 < p := by
    by_contra! h
    exact out (mem_union_right _ (name.mpr ⟨p,h,cp⟩))
  refine ⟨p-1, ⟨by omega, by omega⟩, ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
  unfold Frisch
  rw [Nat.sub_add_cancel (by omega), cp]
  refine ⟨fun h => out (mem_union_left _ h), ?_⟩
  intro m
  obtain ⟨q, hq, cq⟩ := name.mp m
  have : p ≤ q := Nat.find_min' ex cq
  omega

def ZweiStellen (w : ℕ → Fin k) (A : Finset (Fin k)) :=
  ∃ t u, Bereich t ∧ Frisch w A t ∧ t < u ∧ Bereich u ∧ Frisch w A u

theorem stellen (big : 27 ≤ (spaet w).card) :
    ZweiStellen w A ∨ 3 ≤ (spaet w ∩ A).card := by
  by_cases ok : ZweiStellen w A
  · exact Or.inl ok
  have few : (spaet w \ (A ∪ namen w 21)).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb d hd
    obtain ⟨t, ht, ft, ct⟩ := erst hb
    obtain ⟨u, hu, fu, cu⟩ := erst hd
    rcases lt_trichotomy t u with tu|eq|ut
    · exact (ok ⟨t, u, ht, ft, tu, hu, fu⟩).elim
    · subst u
      exact ct.symm.trans cu
    · exact (ok ⟨u, t, hu, fu, ut, ht, ft⟩).elim
  have first : (namen w 21).card ≤ 22 :=
    card_image_le.trans (card_range _).le
  have sub : spaet w ⊆ ((spaet w ∩ A) ∪ namen w 21) ∪ (spaet w \ (A ∪ namen w 21)) := by
    intro b hb
    by_cases h : b ∈ A ∪ namen w 21
    · exact mem_union_left _ (mem_union.mpr ((mem_union.mp h).imp_left
        (fun ha => mem_inter.mpr ⟨hb, ha⟩)))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hb, h⟩)
  have ub := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (spaet w ∩ A) (namen w 21)
  exact Or.inr (by omega)

theorem Weg.auswahl (g : Weg c X W h j) (A : Finset (Fin k)) :
    ZweiStellen (wort c X W h j) A ∨ 3 ≤ (spaet (wort c X W h j) ∩ A).card := by
  let v := wort c X W h j
  have many : (Ico 16 121).card ≤ (spaet v).card * 4 := by
    have eq : (Ico 16 121).card = ∑ b ∈ spaet v, ((Ico 16 121).filter fun p => v p = b).card :=
      card_eq_sum_card_fiberwise (f := v) (fun _ hp => mem_image_of_mem _ hp)
    rw [eq]
    calc
      _ ≤ ∑ _b ∈ spaet v, 4 := by
        apply sum_le_sum
        intro b _
        refine (card_le_card ?_).trans (g.vier (N := 121) (by decide) b)
        intro p hp
        obtain ⟨h, e⟩ := mem_filter.mp hp
        obtain ⟨l, u⟩ := mem_Ico.mp h
        exact trifft.mpr ⟨⟨by omega, u⟩, e⟩
      _ = _ := by simp
  rw [Nat.card_Ico] at many
  exact stellen (w := v) (by omega)
end Gross.B
