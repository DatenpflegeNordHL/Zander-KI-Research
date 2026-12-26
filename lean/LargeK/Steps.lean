/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.NewColors

/-! Steps on arbitrarily colored points. -/

open Finset Reduction Stack
namespace Gross
variable {n k : ℕ} {c : Cube n → Fin k} {X V S : Cube n} {F A : Finset (Fin k)}

theorem aufReihe {r : ℕ} (same : Gleich (fun I => c (X ∪ I)) S r)
    {W : Cube n} (ws : W ⊆ S) (cw : W.card = r) : Reihe c X W :=
  fun I J hI hJ eq => same I J (hI.trans ws) (hJ.trans ws) eq ((card_le_card hI).trans cw.le)

/-- On a level that is not homogeneous, 6145 new colors suffice for at most 8192 points. -/
theorem weiterHalb {B H : ℕ} (step : SchrittHalb) (pick : AuswahlAb 2048 (8192 + 2*B) H)
    (free : ¬ Diamond c) (s : Stand c X F A) (old : A.card ≤ 2*B)
    (dis : Disjoint X V) (size : H ≤ V.card) :
    ∃ X' F' A', X ⊂ X' ∧ X' ⊆ X ∪ V ∧ Stand c X' F' A' ∧
      preis5 c X' F' A' + 2 * X'.card ≤ preis5 c X F A + 2 * X.card := by
  let g := fun I => c (X ∪ I)
  obtain ⟨S, sv, cs, test⟩ := pick n _ g g V size
  rcases alternative (test g (Or.inl rfl)) with same | diff
  · obtain ⟨W, ws, cw⟩ := exists_subset_card_eq (show 2048 ≤ S.card by omega)
    have wv := ws.trans sv
    obtain ⟨Z, P, Q, xz, zw, rest⟩ := step n k c X W F A free s
      (disjoint_of_subset_right wv dis) cw (aufReihe same ws cw)
    exact ⟨Z, P, Q, xz, zw.trans (union_subset_union (Subset.refl _) wv), rest⟩
  · obtain ⟨W, ws, pos, small, D, df, cd, wit⟩ := sammle (t := 6145) s (Subset.refl X)
      (disjoint_of_subset_right sv dis) (by decide) (by omega) diff
    obtain ⟨s', sub, add⟩ := speichere s subset_union_left df wit
    have wv := ws.trans sv
    have ct := card_union_of_disjoint (disjoint_of_subset_right wv dis)
    refine ⟨X ∪ W, F \ D, A ∪ D, ⟨subset_union_left, ?_⟩,
      union_subset_union (Subset.refl _) wv, s', ?_⟩
    · intro rev
      have := card_le_card rev
      omega
    · unfold preis5
      split_ifs <;> omega

/-- In both cases the block W next to h has at most 360 points. -/
theorem weiterZwei {M L : ℕ} (step : SchrittZwei) (pick : AuswahlAb 120 (360 + M) L)
    (free : ¬ Diamond c) (s : Stand c X F A) (old : A.card ≤ M)
    (h : Fin n) (hx : h ∉ X) (hv : h ∉ V) (dis : Disjoint X V) (size : L ≤ V.card) :
    ∃ W ⊆ V, W.card ≤ 360 ∧ ∃ X' F' A',
      insert h X ⊆ X' ∧ X' ⊆ insert h X ∪ W ∧ Stand c X' F' A' ∧ A'.card ≤ A.card + 241 ∧
      preis4 c X' F' A' + 2 * X'.card ≤ preis4 c X F A + 2 * X.card := by
  let g := fun I => c (X ∪ I)
  let g' := fun I => c (insert h X ∪ I)
  obtain ⟨S, sv, cs, test⟩ := pick n _ g g' V size
  have cases : (Gleich g S 120 ∧ Gleich g' S 120) ∨
      ∃ Y, X ⊆ Y ∧ Y ⊆ insert h X ∧ Bunt (fun I => c (Y ∪ I)) S 120 := by
    rcases alternative (test g (Or.inl rfl)) with a | b
    · rcases alternative (test g' (Or.inr rfl)) with a' | b'
      · exact Or.inl ⟨a, a'⟩
      · exact Or.inr ⟨insert h X, subset_insert _ _, Subset.refl _, b'⟩
    · exact Or.inr ⟨X, Subset.refl _, subset_insert _ _, b⟩
  rcases cases with ⟨a, a'⟩ | ⟨Y, xy, yh, diff⟩
  · obtain ⟨W, ws, cw⟩ := exists_subset_card_eq (show 120 ≤ S.card by omega)
    have wv := ws.trans sv
    obtain ⟨Z, P, Q, xz, zw, s', more, paid⟩ := step n k c X W h F A free s
      (disjoint_of_subset_right wv dis) hx (fun hw => hv (wv hw)) cw
      (aufReihe a ws cw) (aufReihe a' ws cw)
    exact ⟨W, wv, by omega, Z, P, Q, xz, by rwa [insert_union], s', by omega, paid⟩
  · have ys := disjoint_of_subset_left yh
      (disjoint_of_subset_right sv (disjoint_insert_left.mpr ⟨hv, dis⟩))
    obtain ⟨W, ws, _, small, D, df, cd, wit⟩ := sammle (t := 241) s xy ys
      (by decide) (by omega) diff
    have xz : X ⊆ insert h X ∪ W := (subset_insert h X).trans subset_union_left
    obtain ⟨s', sub, add⟩ := speichere s xz df (by
      intro b hb
      obtain ⟨Z, lt, col⟩ := wit b hb
      exact ⟨Z, lt.trans_subset (union_subset_union yh (Subset.refl _)), col⟩)
    refine ⟨W, ws.trans sv, by omega, insert h X ∪ W, F \ D, A ∪ D,
      subset_union_left, Subset.refl _, s', by omega, ?_⟩
    have count := card_union_le (insert h X) W
    rw [card_insert_of_notMem hx] at count
    unfold preis4
    split_ifs <;> omega

end Gross
