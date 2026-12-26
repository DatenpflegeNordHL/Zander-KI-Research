/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Diagonale
import Mathlib.Combinatorics.SetFamily.LYM

/-! Seven colours: from A(7,2) and A(6,2) to `R₇(D₅) = R₇(D₆) = 28`, with the lower bound by
blocks of four ranks and with an independent formulation of the definitions, stated for any number of colours. -/

open Finset
namespace Kern
variable {n m : ℕ}

/-- **Seven colours, 28 points.** -/
theorem sieben_oben (h2 : Anker 7 2 27) (h1 : Anker 6 2 23) :
    ∀ c : Finset (Fin 28) → Fin 7, Raute 6 c :=
  diagonale (q := 5) (by omega) h2 h1 fun j a b => by
    obtain rfl : j = 6 := by omega
    exact diagonale (q := 4) (by omega) h1 anker52 fun j a b => by omega

/-! ### Lower bound -/

/-- Colour of a set: its rank divided by four. -/
def rangblock (m n : ℕ) (lt : n < 4*m) (x : Finset (Fin n)) : Fin m :=
  ⟨x.card / 4, by have := card_le_univ x; rw [Fintype.card_fin] at this; omega⟩

/-- A block has only two ranks strictly inside, so antichains there have at most three sets. -/
theorem rangblock_frei {j : ℕ} (four : 4 ≤ j) (lt : n < 4*m) : ¬ Raute j (rangblock m n lt) := by
  rintro ⟨lo, hi, f, e, _, mid, anti⟩
  have sub : lo ⊆ hi := (mid ⟨0, by omega⟩).1.subset.trans (mid ⟨0, by omega⟩).2.subset
  have e : lo.card / 4 = hi.card / 4 := congrArg Fin.val e
  have le := card_le_card sub
  obtain ⟨g, out, _, all⟩ := koordinaten (n := hi.card - lo.card) sub (by omega)
  choose z hz using fun i => all (f i) (mid i).1.subset (mid i).2.subset
  have inj : Function.Injective z := fun i k eq => by
    by_contra ne
    exact anti i k ne (by rw [← hz i, ← hz k, eq])
  have A : IsAntichain (· ⊆ ·) (SetLike.coe (univ.image z)) := by
    intro x hx y hy ne s
    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    refine anti i k (fun h => ne (by rw [h])) ?_
    rw [← hz i, ← hz k]
    exact (hebung_sub out).mpr s
  have sp := A.sperner
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, Fintype.card_fin] at sp
  have small : hi.card - lo.card ≤ 3 := by omega
  generalize hi.card - lo.card = r at sp small
  have : r.choose (r/2) ≤ 3 := by interval_cases r <;> decide
  omega

/-- Fewer middle sets are easier. -/
theorem Raute.weniger {k i j : ℕ} {c : Finset (Fin n) → Fin k} (h : Raute j c) (le : i ≤ j) :
    Raute i c := by
  obtain ⟨lo, hi, f, a, b, d, e⟩ := h
  exact ⟨lo, hi, fun x => f (Fin.castLE le x), a, fun x => b _, fun x => d _, fun x y ne =>
    e _ _ fun h => ne (Fin.castLE_injective le h)⟩

/-! ### Independent formulation -/

/-- A tuple of strictly intermediate sets in one colour. For each pair of different indices
there is an element on each side missing from the other set. -/
def Einfarbig (m j : ℕ) (c : Set (Fin n) → Fin m) : Prop :=
  ∃ (t : Fin m) (A B : Set (Fin n)) (M : Fin j → Set (Fin n)),
    c A = t ∧ c B = t ∧
    (∀ i, c (M i) = t ∧ A ⊂ M i ∧ M i ⊂ B) ∧
    ∀ i k, i ≠ k → (∃ x ∈ M i, x ∉ M k) ∧ (∃ y ∈ M k, y ∉ M i)

/-- The dimensions in which every colouring with `m` colours contains `D_j`. -/
def dimensionen (m j : ℕ) : Set ℕ := {n | ∀ c : Set (Fin n) → Fin m, Einfarbig m j c}

theorem einfarbig_iff {j : ℕ} (c : Set (Fin n) → Fin m) :
    Einfarbig m j c ↔ Raute j (fun X : Finset (Fin n) => c ↑X) := by
  classical
  constructor
  · rintro ⟨t, A, B, M, ha, hb, hm, hinc⟩
    refine ⟨A.toFinset, B.toFinset, fun i => (M i).toFinset, ?_, ?_, ?_, ?_⟩
    · simpa only [Set.coe_toFinset] using ha.trans hb.symm
    · intro i
      simpa only [Set.coe_toFinset] using (hm i).1.trans ha.symm
    · intro i
      exact ⟨Set.toFinset_ssubset_toFinset.mpr (hm i).2.1,
        Set.toFinset_ssubset_toFinset.mpr (hm i).2.2⟩
    · intro i k hne hsub
      exact Set.not_subset.mpr (hinc i k hne).1 (Set.toFinset_subset_toFinset.mp hsub)
  · rintro ⟨A, B, M, e, hm, hlt, hinc⟩
    refine ⟨c ↑A, ↑A, ↑B, fun i => ↑(M i), rfl, e.symm, ?_, ?_⟩
    · intro i
      exact ⟨hm i, Finset.coe_ssubset.mpr (hlt i).1, Finset.coe_ssubset.mpr (hlt i).2⟩
    · intro i k hne
      exact ⟨Finset.not_subset.mp (hinc i k hne), Finset.not_subset.mp (hinc k i hne.symm)⟩

theorem dimensionen_iff {j : ℕ} :
    n ∈ dimensionen m j ↔ ∀ c : Finset (Fin n) → Fin m, Raute j c := by
  classical
  constructor
  · intro h c
    have d := (einfarbig_iff _).mp (h (fun X => c X.toFinset))
    simpa only [Finset.toFinset_coe] using d
  · intro h c
    exact (einfarbig_iff c).mpr (h _)

/-- Upper bound for `D₆` and rank blocks give the exact least dimension for `D₅` and `D₆`. -/
theorem kleinste (h : ∀ c : Finset (Fin (4*m)) → Fin m, Raute 6 c) {j : ℕ} (a : 4 ≤ j)
    (b : j ≤ 6) : IsLeast (dimensionen m j) (4*m) := by
  refine ⟨dimensionen_iff.mpr fun c => (h c).weniger b, fun n hn => ?_⟩
  by_contra! lt
  exact rangblock_frei a lt (dimensionen_iff.mp hn _)

open scoped Classical in
/-- Only defined with evidence of a forcing dimension, so no default value is needed. -/
noncomputable def ramseyzahl (m j : ℕ) (h : (dimensionen m j).Nonempty) : ℕ := Nat.find h

theorem ramseyzahl_eq {j : ℕ} (h : IsLeast (dimensionen m j) n) :
    ramseyzahl m j ⟨n, h.1⟩ = n := by
  classical
  have hex : (dimensionen m j).Nonempty := ⟨n, h.1⟩
  exact Nat.le_antisymm (Nat.find_min' hex h.1) (h.2 (Nat.find_spec hex))

/-- 28 is the least `n` such that every colouring of the subsets of an `n`-element set with seven
colours contains a monochromatic induced `D₅`, and likewise for `D₆`. -/
theorem sieben_genau (h2 : Anker 7 2 27) (h1 : Anker 6 2 23) :
    IsLeast (dimensionen 7 5) 28 ∧ IsLeast (dimensionen 7 6) 28 :=
  ⟨kleinste (sieben_oben h2 h1) (by omega) (by omega),
    kleinste (sieben_oben h2 h1) (by omega) (by omega)⟩

/-- `R₇(D₅) = R₇(D₆) = 28`. -/
theorem sieben_zahlen (h2 : Anker 7 2 27) (h1 : Anker 6 2 23) :
    ramseyzahl 7 5 ⟨28, (sieben_genau h2 h1).1.1⟩ = 28 ∧
    ramseyzahl 7 6 ⟨28, (sieben_genau h2 h1).2.1⟩ = 28 :=
  ⟨ramseyzahl_eq (sieben_genau h2 h1).1, ramseyzahl_eq (sieben_genau h2 h1).2⟩

end Kern
