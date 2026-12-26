/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.NewColors

/-! The reserve. It is chosen only once. -/

open Finset Reduction Stack
namespace Gross
variable {n k : ℕ} {c : Cube n → Fin k} {X R S : Cube n} {F A : Finset (Fin k)}

/-- The remaining intervals that are allowed: they contain all protected points and at most the
reserved ones. -/
def Ende (c : Cube n → Fin k) (R W : Cube n) : Prop :=
  ∀ (X : Cube n) (F A : Finset (Fin k)), Stand c X F A →
    preis4 c X F A + 2 * X.card ≤ 2 * n → Xᶜ ⊆ R → R \ W ⊆ Xᶜ → False

theorem komplementReihe {r : ℕ} (same : Gleich (fun I => c Iᶜ) S r)
    (xs : Xᶜ ⊆ S) (small : Xᶜ.card ≤ r) : Reihe c X Xᶜ := by
  intro I J hI hJ eq
  have count (U : Cube n) (hu : U ⊆ Xᶜ) : (X ∪ U).card = X.card + U.card :=
    card_union_of_disjoint (disjoint_right.mpr fun _ h => mem_compl.mp (hu h))
  have sub (U : Cube n) : (X ∪ U)ᶜ ⊆ Xᶜ := compl_subset_compl.mpr subset_union_left
  have col := same (X ∪ I)ᶜ (X ∪ J)ᶜ ((sub I).trans xs) ((sub J).trans xs)
    (by rw [card_compl, card_compl, count I hI, count J hJ, eq]) ((card_le_card (sub I)).trans small)
  simpa only [compl_compl] using col

/-- The fixed part T stays available. Its extensions in the remaining interval have too many different
colors, even at the lower price for old colors. -/
theorem zuViele {Q : ℕ} (s : Stand c X F A) (paid : preis4 c X F A + 2 * X.card ≤ 2 * n)
    (xr : Xᶜ ⊆ R) (big : 5 * Q ≤ Xᶜ.card)
    {T : Cube n} (tx : T ⊆ Xᶜ) (small : T.card < 2 * Q)
    (inj : ∀ x ∈ R \ T, ∀ y ∈ R \ T, c (insert x T)ᶜ = c (insert y T)ᶜ → x = y) :
    False := by
  have sub : Xᶜ \ T ⊆ R \ T := by
    intro x hx
    obtain ⟨h, nt⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨xr h, nt⟩
  have many : (Xᶜ \ T).card ≤ (F ∪ A).card := by
    refine card_le_card_of_injOn (fun x => c (insert x T)ᶜ) ?_
      (fun x hx y hy => inj x (sub hx) y (sub hy))
    intro x hx
    have le : insert x T ⊆ Xᶜ := insert_subset (mem_sdiff.mp hx).1 tx
    have h := compl_subset_compl.mpr le
    rw [compl_compl] at h
    exact s.alle _ h
  have both := many.trans (card_union_le _ _)
  have size := card_sdiff_add_card_eq_card tx
  have cnt := card_compl X
  rw [Fintype.card_fin] at cnt
  unfold preis4 at paid
  omega

/-- We provide Q points for the steps. If a level is not homogeneous, these points avoid the
*original* fixed part T. -/
theorem reserve {Q N : ℕ} (close : Abschluss) (pick : AuswahlAb (2*Q) (6*Q) N)
    (free : ¬ Diamond c) (size : N ≤ n) :
    ∃ R W : Cube n, W ⊆ R ∧ Q ≤ W.card ∧ Ende c R W := by
  let g : Cube n → Fin k := fun I => c Iᶜ
  obtain ⟨S, _, cs, test⟩ := pick n _ g g univ (by simpa using size)
  rcases alternative (test g (Or.inl rfl)) with same | ⟨T, ts, small, inj⟩
  · obtain ⟨R, rs, cr⟩ := exists_subset_card_eq (show 2 * Q ≤ S.card by omega)
    refine ⟨R, R, Subset.refl _, by omega, ?_⟩
    intro X F A s paid xr _
    have row := komplementReihe same (xr.trans rs) ((card_le_card xr).trans cr.le)
    have := close n k c X F A free s row
    omega
  · have tot := card_sdiff_add_card_eq_card ts
    obtain ⟨W, ws, cw⟩ := exists_subset_card_eq (show Q ≤ (S \ T).card by omega)
    have sub := ws.trans sdiff_subset
    refine ⟨S, W, sub, cw.ge, ?_⟩
    intro X F A s paid xs keep
    have tx : T ⊆ Xᶜ := by
      intro x hx
      exact keep (mem_sdiff.mpr ⟨ts hx, fun hw => (mem_sdiff.mp (ws hw)).2 hx⟩)
    have cnt := card_sdiff_add_card_eq_card sub
    have le := card_le_card keep
    exact zuViele s paid xs (by omega) tx small inj

end Gross
