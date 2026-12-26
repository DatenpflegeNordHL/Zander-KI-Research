/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Exchange

/-! The state after the cut. The colors of the prefix are stored as old colors. Old and stored
colors that no longer occur above the cut are dropped. -/
open Finset Reduction
open scoped Classical
namespace Gross.B
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {h : Fin n} {j t : ℕ}
  {F A : Finset (Fin k)}

/-- t is the level in W at which we cut. The prefix ends at position t of the word, and the new set
has position t+1. Since j ≤ 14, it suffices that t ≥ 21. -/
def Bereich (t : ℕ) := 21 ≤ t ∧ t ≤ 120
def namen (w : ℕ → Fin k) (t : ℕ) := (range (t+1)).image w
def Lebt (c : Cube n → Fin k) (Y : Cube n) (b : Fin k) := ∃ Z, Y ⊆ Z ∧ c Z = b
noncomputable def ziel (X W : Cube n) (h : Fin n) (t : ℕ) := insert h X ∪ teil W t
noncomputable def altNeu (c : Cube n → Fin k) (Y : Cube n) (A M : Finset (Fin k)) :=
  (A ∪ M).filter (Lebt c Y)

theorem name {w : ℕ → Fin k} {b : Fin k} : b ∈ namen w t ↔ ∃ p ≤ t, w p = b := by
  simp [namen]
theorem altNeu_iff {Y : Cube n} {M : Finset (Fin k)} {b : Fin k} :
    b ∈ altNeu c Y A M ↔ (b ∈ A ∨ b ∈ M) ∧ Lebt c Y b := by simp [altNeu]

theorem neuerStand {Y : Cube n} {M : Finset (Fin k)} (s : Stand c X F A)
    (xy : X ⊆ Y) (mark : ∀ b ∈ M, ∃ Z, Z ⊂ Y ∧ c Z = b) :
    Stand c Y (F \ M) (altNeu c Y A M) := by
  constructor
  · apply disjoint_left.mpr
    intro b hb hA
    obtain ⟨bf, bm⟩ := mem_sdiff.mp hb
    exact disjoint_left.mp s.fremd bf (((altNeu_iff.mp hA).1).resolve_right bm)
  · intro Z yz
    have old := mem_union.mp (s.alle Z (xy.trans yz))
    by_cases h : c Z ∈ A ∨ c Z ∈ M
    · exact mem_union_right _ (altNeu_iff.mpr ⟨h, Z, yz, rfl⟩)
    · push Not at h
      exact mem_union_left _ (mem_sdiff.mpr ⟨old.resolve_right h.1, h.2⟩)
  · intro b hb
    rcases (altNeu_iff.mp hb).1 with ha|hm
    · obtain ⟨Z, zx, cz⟩ := s.zeuge b ha
      exact ⟨Z, zx.trans_subset xy, cz⟩
    · exact mark b hm

theorem limit {Y : Cube n} {w : ℕ → Fin k} (ht : Bereich t) :
    (altNeu c Y A (namen w t)).card ≤ A.card + 121 := by
  have h := (card_filter_le (A ∪ namen w t) (Lebt c Y)).trans (card_union_le _ _)
  have he : (namen w t).card ≤ (range (t+1)).card := card_image_le
  rw [card_range] at he
  exact h.trans (Nat.add_le_add_left (he.trans (Nat.succ_le_succ ht.2)) _)

namespace Weg
local notation "w" => wort c X W h j
local notation "Y" => ziel X W h t
variable (g : Weg c X W h j)
include g

omit g in
theorem alle (s : Stand c X F A) (p : ℕ) : w p ∈ F ∪ A :=
  s.alle _ ((klein p).trans subset_union_left)

theorem block (ht : Bereich t) : teil W t ⊆ W ∧ (teil W t).card = t :=
  teil_spec (by rw [g.m]; exact ht.2)

theorem ende (ht : Bereich t) : c Y = w (t+1) := by
  have h1 := ht.1
  have h2 := g.j14
  simp [wort, basis, idx, show ¬t+1 ≤ j by omega, ziel, farbe]

theorem vor {p : ℕ} (ht : Bereich t) (pt : p ≤ t) : idx j p < t := by
  have := ht.1
  have := g.j14
  unfold idx
  split <;> omega

theorem mark (ht : Bereich t) (b : Fin k) (hb : b ∈ namen w t) :
    ∃ Z, Z ⊂ Y ∧ c Z = b := by
  obtain ⟨p, pt, hp⟩ := name.mp hb
  obtain ⟨tw, ct⟩ := g.block ht
  have lt := g.vor ht pt
  obtain ⟨I, it, ci⟩ := exists_subset_card_eq (show idx j p ≤ (teil W t).card by omega)
  have sub : I ⊂ teil W t := ⟨it, fun e => by have := card_le_card e; omega⟩
  exact ⟨basis X h j p ∪ I, (echt (g.dis p) tw sub).trans_subset
    (union_subset_union (gross p) (Subset.refl _)), (rang (g.row p) (it.trans tw) ci).trans hp⟩

theorem sperre {p q : ℕ} {b : Fin k} (ht : Bereich t) (pq : p < q) (qt : q ≤ t)
    (hp : w p = b) (hq : w q = b) (lt : idx j p < idx j q) (live : Lebt c Y b) :
    Eng (idx j p) (idx j q) t := by
  obtain ⟨Z, yz, cz⟩ := live
  obtain ⟨tw, ct⟩ := g.block ht
  have itop := g.vor ht qt
  obtain ⟨I, it, ci⟩ := exists_subset_card_eq (show idx j p ≤ (teil W t).card by omega)
  exact abstand g.free (g.row q) (g.dis q) it tw ci ct
    (union_subset_union (mono pq) (Subset.refl _))
    ((union_subset_union (gross q) (Subset.refl _)).trans yz)
    ((rang (g.row p) (it.trans tw) ci).trans (hp.trans hq.symm))
    (cz.trans hq.symm) lt itop

theorem sperre_alt {b : Fin k} (ht : Bereich t) (zeug : ∃ L ⊆ X, c L = b)
    (live : Lebt c Y b) : (treffer w (t+1) b).card = 0 := by
  obtain ⟨Z, yz, cz⟩ := live
  obtain ⟨L, lx, cl⟩ := zeug
  obtain ⟨tw, ct⟩ := g.block ht
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨⟨pi, pt⟩, cp⟩ := trifft.mp hp
  have := index j p
  have eng := abstand g.free (g.row p) (g.dis p) (empty_subset _) tw card_empty ct
    ((lx.trans (klein p)).trans subset_union_left)
    ((union_subset_union (gross p) (Subset.refl _)).trans yz)
    (cl.trans cp.symm) (cz.trans cp.symm) (by omega) (g.vor ht (by omega))
  have := eng.1
  have := ht.1
  omega
end Weg
end Gross.B
