/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Crossing

/-! Positions p of the word start at zero. The positions j and j+1 have the same level j in W. -/
open Finset Reduction
namespace Gross.B
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {h : Fin n} {j : ℕ}

def idx (j p : ℕ) := if p ≤ j then p else p-1
def basis (X : Cube n) (h : Fin n) (j p : ℕ) := if p ≤ j then X else insert h X
noncomputable def wort (c : Cube n → Fin k) (X W : Cube n) (h : Fin n) (j p : ℕ) :=
  farbe c (basis X h j p) W (idx j p)

theorem index (j p : ℕ) : idx j p ≤ p ∧ p ≤ idx j p+1 := by
  unfold idx
  split <;> omega

theorem index_mono {p q : ℕ} (j : ℕ) (pq : p < q) : idx j p ≤ idx j q := by
  have := index j p
  have := index j q
  omega

theorem index_oben {p : ℕ} (jp : j < p) : idx j p = p-1 := ite_eq_right (by omega)

theorem index_gleich {p q : ℕ} (pq : p < q) (e : idx j p = idx j q) :
    p = j ∧ q = j+1 := by
  unfold idx at e
  split_ifs at e <;> omega

structure Weg (c : Cube n → Fin k) (X W : Cube n) (h : Fin n) (j : ℕ) : Prop where
  free : ¬ Diamond c
  dw : Disjoint X W
  hx : h ∉ X
  hw : h ∉ W
  m : W.card = 120
  u : Reihe c X W
  v : Reihe c (insert h X) W
  j6 : 6 ≤ j
  j14 : j ≤ 14
  mitte : farbe c X W j = farbe c (insert h X) W j →
    j = 10 ∧ ∀ i, 6 ≤ i → i ≤ 14 → farbe c X W i = farbe c (insert h X) W i

theorem wahl (free : ¬ Diamond c) (dw : Disjoint X W) (hx : h ∉ X) (hw : h ∉ W)
    (m : W.card = 120) (u : Reihe c X W) (v : Reihe c (insert h X) W) :
    ∃ j, Weg c X W h j := by
  by_cases e : ∀ i, 6 ≤ i → i ≤ 14 → farbe c X W i = farbe c (insert h X) W i
  · exact ⟨10, free, dw, hx, hw, m, u, v, by decide, by decide, fun _ => ⟨rfl, e⟩⟩
  push Not at e
  obtain ⟨i, hi, il, ne⟩ := e
  exact ⟨i, free, dw, hx, hw, m, u, v, hi, il, fun eq => (ne eq).elim⟩

namespace Weg
variable (g : Weg c X W h j)
include g

theorem row (p : ℕ) : Reihe c (basis X h j p) W := by
  unfold basis
  split
  · exact g.u
  · exact g.v

theorem dis (p : ℕ) : Disjoint (basis X h j p) W := by
  unfold basis
  split
  · exact g.dw
  · exact disjoint_insert_left.mpr ⟨g.hw, g.dw⟩

omit g in
theorem klein (p : ℕ) : X ⊆ basis X h j p := by
  unfold basis
  split <;> simp

omit g in
theorem gross (p : ℕ) : basis X h j p ⊆ insert h X := by
  unfold basis
  split <;> simp

omit g in
theorem mono {p q : ℕ} (pq : p < q) : basis X h j p ⊆ basis X h j q := by
  by_cases e : p ≤ j
  · rw [basis, ite_eq_left e]
    exact klein _
  · rw [show basis X h j q = insert h X from ite_eq_right (by omega)]
    exact gross _

theorem start : wort c X W h j 0 = c X := by
  simpa [wort, basis, idx] using null g.u

theorem luecke {p q r : ℕ} {b : Fin k} (pq : p < q) (qr : q < r) (rm : r ≤ 121)
    (hp : wort c X W h j p = b) (hq : wort c X W h j q = b) (hr : wort c X W h j r = b)
    (pi : idx j p < idx j q) (ir : idx j q < idx j r) : Eng (idx j p) (idx j q) (idx j r) := by
  have top : idx j r ≤ W.card := by
    rw [g.m]
    have := g.j14
    unfold idx
    split <;> omega
  exact tripel g.free (g.row p) (g.row q) (g.row r) (g.dis q) (mono pq) (mono qr)
    pi ir top hp hq hr

theorem paar_alt {p q : ℕ} {b : Fin k}
    (zeug : ∃ L ⊆ X, c L = b) (pq : p < q) (qm : q ≤ 121)
    (hp : wort c X W h j p = b) (hq : wort c X W h j q = b)
    (pi : 0 < idx j p) (iq : idx j p < idx j q) : Eng 0 (idx j p) (idx j q) := by
  have top : idx j q ≤ W.card := by
    rw [g.m]
    have := g.j14
    unfold idx
    split <;> omega
  obtain ⟨L, lx, cl⟩ := zeug
  exact paar g.free (g.row p) (g.row q) (g.dis p) (mono pq) hp hq
    ⟨L, lx.trans (klein p), cl⟩ pi iq top

end Weg
end Gross.B
