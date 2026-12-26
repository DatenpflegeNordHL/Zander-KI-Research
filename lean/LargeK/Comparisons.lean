/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Positions

/-! Homogeneous comparisons on (i+1)-sets decide whether level i is homogeneous. -/

open Finset Reduction
namespace Gross
variable {n i : ℕ} {β : Type} {S T U : Cube n} {g : Cube n → β}

def vergleich (g : Cube n → β) (U : Cube n) (j : ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, stelle U x = j → stelle U y = j + 1 → g (U.erase x) = g (U.erase y)

/-- If neighboring deletions are equivalent, then all deletions are. -/
theorem streichungen (cu : U.card = i + 1) (all : ∀ j < i, vergleich g U j)
    (x : Fin n) (hx : x ∈ U) (y : Fin n) (hy : y ∈ U) :
    g (U.erase x) = g (U.erase y) := by
  obtain ⟨a, ha, first⟩ := stelle_alle (U := U) (j := 0) (by omega)
  have every (z : Fin n) (hz : z ∈ U) : g (U.erase a) = g (U.erase z) := by
    have small := stelle_lt hz
    generalize he : stelle U z = l at small ⊢
    induction l generalizing z with
    | zero =>
      rw [stelle_inj U ha hz (first.trans he.symm)]
    | succ l ih =>
      obtain ⟨w, hw, pos⟩ := stelle_alle (U := U) (j := l) (by omega)
      exact (ih w hw pos (by omega)).trans (all l (by omega) w hw z hz pos he)
  exact (every x hx).symm.trans (every y hy)

/-- Exchange an element of I for an element of J that is missing.
The number of elements of I outside J decreases. -/
theorem rangGleich (all : ∀ U ⊆ S, U.card = i + 1 → ∀ j < i, vergleich g U j)
    (I J : Cube n) (si : I ⊆ S) (sj : J ⊆ S) (ci : I.card = i) (cj : J.card = i) :
    g I = g J := by
  generalize he : (I \ J).card = d
  induction d using Nat.strong_induction_on generalizing I with
  | ind d ih =>
    by_cases sub : I ⊆ J
    · rw [eq_of_subset_of_card_le sub (by omega)]
    obtain ⟨x, xi, xj⟩ := not_subset.mp sub
    have rev : ¬ J ⊆ I := fun h => sub (eq_of_subset_of_card_le h (by omega)).symm.subset
    obtain ⟨y, yj, yi⟩ := not_subset.mp rev
    let V := insert y I
    have vs : V ⊆ S := insert_subset (sj yj) si
    have cv : V.card = i + 1 := by unfold V; rw [card_insert_of_notMem yi, ci]
    have xv : x ∈ V := mem_insert_of_mem xi
    have eq := streichungen cv (all V vs cv) y (mem_insert_self _ _) x xv
    have del : V.erase y = I := erase_insert yi
    rw [del] at eq
    have less : V.erase x \ J ⊂ I \ J := by
      constructor
      · intro z hz
        obtain ⟨hv, hj⟩ := mem_sdiff.mp hz
        have h := mem_insert.mp (mem_of_mem_erase hv)
        exact mem_sdiff.mpr ⟨h.resolve_left (fun e => hj (e.symm ▸ yj)), hj⟩
      · intro h
        exact notMem_erase x V (mem_sdiff.mp (h (mem_sdiff.mpr ⟨xi, xj⟩))).1
    exact eq.trans (ih _ ((card_lt_card less).trans_eq he) _ ((erase_subset x V).trans vs)
      (by rw [card_erase_of_mem xv, cv]; omega) rfl)

/-- Two elements in the same gap correspond to neighboring positions of deletion. -/
theorem luecke {j : ℕ} {x y : Fin n} (nx : x ∉ T) (ny : y ∉ T) (lt : x < y)
    (px : stelle T x = j) (py : stelle T y = j)
    (eq : g (insert x T) = g (insert y T)) :
    vergleich g (insert x (insert y T)) j := by
  let V := insert x (insert y T)
  have hx : x ∈ V := mem_insert_self _ _
  have hy : y ∈ V := mem_insert_of_mem (mem_insert_self _ _)
  have nx' : x ∉ insert y T := fun h => nx ((mem_insert.mp h).resolve_left lt.ne)
  have a : stelle V x = j := by
    unfold V
    rw [stelle_nach le_rfl, stelle_nach lt.le, px]
  have b : stelle V y = j + 1 := by
    unfold V
    rw [stelle_vor nx' lt, stelle_nach le_rfl, py]
  intro u hu v hv pu pv
  have ux : u = x := stelle_inj V hu hx (pu.trans a.symm)
  have vy : v = y := stelle_inj V hv hy (pv.trans b.symm)
  rw [ux, vy, erase_insert nx', erase_insert_of_ne lt.ne, erase_insert ny]
  exact eq.symm

/-- For each position a single bit decides for all (i+1)-sets. -/
theorem rangtest_von_vergleichen (size : i ≤ S.card)
    (uniform : ∀ U ⊆ S, U.card = i + 1 → ∀ V ⊆ S, V.card = i + 1 →
      ∀ j < i, vergleich g U j ↔ vergleich g V j) :
    Rangtest g S i := by
  by_cases all : ∀ U ⊆ S, U.card = i + 1 → ∀ j < i, vergleich g U j
  · exact Or.inl (rangGleich all)
  push Not at all
  obtain ⟨U, us, cu, j, hj, no⟩ := all
  obtain ⟨T, ts, ct, gap⟩ := festeRaender S (i-1) j (by omega) (by omega)
  refine Or.inr ⟨T, ts, ct, ?_⟩
  have neq (x : Fin n) (hx : x ∈ S \ T) (y : Fin n) (hy : y ∈ S \ T) (lt : x < y)
      (eq : g (insert x T) = g (insert y T)) : False := by
    obtain ⟨xs, nx⟩ := mem_sdiff.mp hx
    obtain ⟨ys, ny⟩ := mem_sdiff.mp hy
    have nx' : x ∉ insert y T := fun h => nx ((mem_insert.mp h).resolve_left lt.ne)
    have cv : (insert x (insert y T)).card = i + 1 := by
      rw [card_insert_of_notMem nx', card_insert_of_notMem ny]
      omega
    exact no ((uniform U us cu _ (insert_subset xs (insert_subset ys ts)) cv j hj).mpr
      (luecke nx ny lt (gap x hx) (gap y hy) eq))
  intro x hx y hy eq
  rcases lt_trichotomy x y with lt | e | lt
  · exact (neq x hx y hy lt eq).elim
  · exact e
  · exact (neq y hy x hx lt eq.symm).elim

end Gross
