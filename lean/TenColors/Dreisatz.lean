/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Paarschritt

namespace Kern

/-- B(j), B(j-1), A(j-1) and A(j-2) imply A(j) for j = r+3 ≥ 6. -/
theorem schritt_BA {r : ℕ} (gross : 3 ≤ r)
    (b : ∀ s, Aus (r+3) (4*r+8) 3 2 s) (b1 : ∀ s, Aus (r+2) (4*r+4) 3 2 s)
    (a1 : Anker (r+2) 3 (4*r+5)) (a2 : Anker (r+1) 3 (4*r+1)) :
    Anker (r+3) 3 (4*r+9) := by
  intro k c P L st hP hL
  -- B(j) forces all dual singletons to have the top colour.
  have blue := st.einer (m := 4*r+8) (by omega) (fun _ _ _ => by rw [hP, hL]; exact b _)
  -- The incidence count on 21 points rules this out.
  exact st.elf (m := 4*r+1) (p := r+1) (by omega) hP (by rw [hL]; exact a1)
    (by rw [hL]; exact b1) (by rw [hL]; exact a2) blue

/-- Q(j), B(j-1) and A(j-2) imply B(j) for j = r+3 ≥ 6. -/
theorem schritt_QB {r : ℕ} (gross : 3 ≤ r)
    (hQ : ∀ s, Aus (r+3) (4*r+6) 3 3 s) (b1 : ∀ s, Aus (r+2) (4*r+4) 3 2 s)
    (a2 : Anker (r+1) 3 (4*r+1)) (s : ℕ) : Aus (r+3) (4*r+8) 3 2 s :=
  Aus.zwei_oben (m := 4*r+1) (p := r+1) (by omega) hQ b1 a2 s

/-- B(j), A(j) and A(j-1) for j = q+2 ≥ 4, using Q only from 6 through j.
The extra copy of A supplies the two preceding indices at the next step. -/
theorem dreisatz {q : ℕ} (gross : 2 ≤ q)
    (hQ : ∀ r, 4 ≤ r → r ≤ q → ∀ s, Aus (r+2) (4*r+2) 3 3 s) :
    (∀ s, Aus (q+2) (4*q+4) 3 2 s) ∧ Anker (q+2) 3 (4*q+5) ∧ Anker (q+1) 3 (4*q+1) := by
  induction q, gross using Nat.le_induction with
  | base => exact ⟨vier12, anker43, anker33⟩
  | succ r hr ih =>
    obtain ⟨b1, a1, a2⟩ := ih (fun i hi le => hQ i hi (by omega))
    rcases (by omega : r = 2 ∨ 3 ≤ r) with rfl | big
    · exact ⟨fuenf16, anker53, a1⟩
    have b := schritt_QB big (hQ (r+1) (by omega) le_rfl) b1 a2
    exact ⟨b, schritt_BA big b b1 a1 a2, a1⟩

/-- Before a possible first failure at m = q+4 ≥ 6 we have Q(m-1), B(m-2)
and A(m-3). No assumption is made at m. -/
theorem vor_erstem_fehler {q : ℕ} (gross : 2 ≤ q)
    (hQ : ∀ r, 4 ≤ r → r ≤ q+1 → ∀ s, Aus (r+2) (4*r+2) 3 3 s) :
    (∀ s, Aus (q+3) (4*q+6) 3 3 s) ∧ (∀ s, Aus (q+2) (4*q+4) 3 2 s) ∧
      Anker (q+1) 3 (4*q+1) := by
  obtain ⟨b, _, a⟩ := dreisatz gross (fun r hr le => hQ r hr (by omega))
  refine ⟨?_, b, a⟩
  rcases (by omega : q = 2 ∨ 3 ≤ q) with rfl | big
  · exact fuenf14m
  · exact hQ (q+1) (by omega) le_rfl

/-- The diagonal formula under Q(j) for all j ≥ 6. -/
theorem formel_drei (hQ : ∀ q, 4 ≤ q → ∀ s, Aus (q+2) (4*q+2) 3 3 s) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel (fun q h => (dreisatz (q := q) (by omega) (fun r hr _ => hQ r hr)).2.1) k

end Kern
