/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Sechs
import SevenColors.Abstieg

/-! The statement A(p,b) in dimension `n`.  The empty set may be uncoloured. -/

open Finset
namespace Kern

/-- No colouring of the nonempty subsets of `Fin n` with `p` colours, `b` of them lower anchors:
strictly below a hit of an anchor its colour has width at most five, all colours avoid `D₆`.
This is A(p,b) for `1 ≤ b ≤ p`.  For `b = 0` it would be stronger, because the uncoloured
empty set cannot be a lower endpoint; there use `Raute` or `b = 1`. -/
def Anker (p b n : ℕ) : Prop :=
  ∀ (k : ℕ) (c : Finset (Fin n) → Fin k) (P L : Finset (Fin k)),
    Auf (fun x => x ≠ ∅) c P L ∅ → P.card = p → L.card = b → False

/-- The conditions persist on a smaller region. -/
theorem Auf.bereich {d k : ℕ} {D E : Finset (Fin d) → Prop} {c : Finset (Fin d) → Fin k}
    {P L H : Finset (Fin k)} (h : Auf D c P L H) (ED : ∀ x, E x → D x) : Auf E c P L H where
  teilL := h.teilL
  teilH := h.teilH
  farben x hx := h.farben x (ED x hx)
  frei a b ha hb e s := h.frei a b (ED a ha) (ED b hb) e
    (s.mono fun x hx => ⟨ED x hx.1, hx.2⟩)
  unten b hb m s := h.unten b (ED b hb) m (s.mono fun x hx => ⟨ED x hx.1, hx.2⟩)
  oben a ha m s := h.oben a (ED a ha) m (s.mono fun x hx => ⟨ED x hx.1, hx.2⟩)
  beide t l m s := h.beide t l m (s.mono fun x hx => ED x hx)

/-- A(3,3): the colour of the full set is one of the three anchors. -/
theorem anker33 : Anker 3 3 9 := by
  intro k c P L h hP hL
  have top : (univ : Finset (Fin 9)) ≠ ∅ := by decide
  obtain rfl : L = P := eq_of_subset_of_card_le h.teilL (by omega)
  have m := h.farben univ top
  obtain ⟨e, _, _, st⟩ := h.intervall (n := 9) (P' := L) (L' := L) (H' := {c univ})
    (subset_univ ∅) (by simp) subset_rfl (singleton_subset_iff.mpr m)
    (fun x a _ => ⟨fun e => by simp [e] at a, h.farben x fun e => by simp [e] at a⟩)
    (fun t ht => .inl ht) (fun t ht => .inr ⟨univ, top, (mem_singleton.mp ht).symm, subset_univ _⟩)
  exact basis1 _ _ _ _ _ st hP hL (by simp) (by simp [m])

/-- A(5,4): the top colour is an anchor or the fifth colour. -/
theorem anker54 : Anker 5 4 15 := by
  intro k c P L h hP hL
  have top : (univ : Finset (Fin 15)) ≠ ∅ := by decide
  have m := h.farben univ top
  obtain ⟨e, _, _, st⟩ := h.intervall (n := 15) (P' := P) (L' := L) (H' := {c univ})
    (subset_univ ∅) (by simp) h.teilL (singleton_subset_iff.mpr m)
    (fun x a _ => ⟨fun e => by simp [e] at a, h.farben x fun e => by simp [e] at a⟩)
    (fun t ht => .inl ht) (fun t ht => .inr ⟨univ, top, (mem_singleton.mp ht).symm, subset_univ _⟩)
  by_cases a : c univ ∈ L
  · exact basis6 _ _ _ _ _ st hP hL (by simp) (by simp [a])
  · exact basis5 _ _ _ _ _ st hP hL (by simp) (by simp [a])

end Kern
