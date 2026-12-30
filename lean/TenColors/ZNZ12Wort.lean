/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNWortBeweis

open Finset
namespace Kern.ZN.Z12
open Wort

def extra (mult : ℕ) (b : Bool) (x : Word) : ℕ :=
  if b then if x 2 = 1 ∧ x 9 = 0 then mult * 7920 else 0
  else mult * 74 + (if x 2 = 1 then mult * 2178 else 0)

def testZ (mult : ℕ) (s : Spec) (E : List Rule) : List ℕ → Word → Bool
  | [], x => decide (costs s false x E + extra mult false x < costs s true x E + extra mult true x)
  | r :: rs, x => (List.range s.n).all fun j => testZ mult s E rs (fun i => if i = r then j else x i)

variable {s : Spec} {mult : ℕ} {E : List Rule}

theorem see (ok : testZ mult s E s.R (fun _ => 0) = true) (x : Word)
    (bound : ∀ i ∈ s.R, x i < s.n) :
    ∃ y, testZ mult s E [] y = true ∧ ∀ i ∈ s.R, y i = x i := by
  suffices ∀ (R : List ℕ) (u : Word), (∀ i ∈ R, x i < s.n) → testZ mult s E R u = true →
      ∃ y, testZ mult s E [] y = true ∧ ∀ i, y i = if i ∈ R then x i else u i by
    obtain ⟨y,h,g⟩ := this _ _ bound ok
    exact ⟨y,h,fun i hi => (g i).trans (by simp [hi])⟩
  intro R
  induction R with
  | nil => exact fun u _ h => ⟨u,h,by simp⟩
  | cons r R ih =>
    intro u b h
    rw [testZ,List.all_eq_true] at h
    obtain ⟨y,a,f⟩ := ih _ (fun i j => b i (List.mem_cons_of_mem _ j))
      (h (x r) (List.mem_range.mpr (b r (by simp))))
    refine ⟨y,a,fun i => ?_⟩
    simp only [f,List.mem_cons]
    split_ifs <;> grind
end Kern.ZN.Z12
