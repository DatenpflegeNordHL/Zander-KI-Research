/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittAlpha
import SevenColors.DrittDreieck

/-! # Twenty-four points

Both minority colours split the points into triangles, and four of these triangles lie on nine
points. -/

open Finset
namespace Kern.Dritt
open Neuner (anz anz_mono)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t A B C : Fin 3}

theorem dreieck_paare {D : Finset (Fin n)} (three : D.card = 3)
    (h : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Adj f t a b) : anz f D t = 3 := by
  unfold Neuner.anz
  rw [filter_true_of_mem, card_powersetCard, three]
  · rfl
  · intro Q hQ
    obtain ⟨sub, two⟩ := mem_powersetCard.mp hQ
    obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp two
    exact (h x (sub (by simp)) y (sub (by simp)) xy).2

/-- The triangles of two points in different triangles carry six pairs. -/
theorem sechs_paare {T : Fin n → Finset (Fin n)} (hT : ∀ x ∈ univ, x ∈ T x ∧ T x ⊆ univ ∧
    (T x).card = 3 ∧ (∀ a ∈ T x, ∀ b ∈ T x, a ≠ b → Adj f t a b) ∧ ∀ y ∈ T x, T y = T x)
    {x y : Fin n} (h : y ∉ T x) : 6 ≤ anz f (T x ∪ T y) t := by
  obtain ⟨-, -, c, D, e⟩ := hT x (mem_univ x)
  obtain ⟨yy, -, c', D', e'⟩ := hT y (mem_univ y)
  rw [anz_union (disjoint_left.mpr fun z hz hz' => h (e z hz ▸ e' z hz' ▸ yy)),
    dreieck_paare c D, dreieck_paare c' D']
  omega

/-- Both colours cannot split the points into triangles. -/
theorem Welt.nicht_zerlegt (w : Welt f A B C) (hB : Zerlegt f B univ) (hC : Zerlegt f C univ) :
    False := by
  classical
  obtain ⟨P, hP⟩ := hB
  obtain ⟨Q, hQ⟩ := hC
  let x : Fin n := ⟨0, by have := w.gross; omega⟩
  obtain ⟨xP, -, cP, DP, -⟩ := hP x (mem_univ x)
  obtain ⟨xQ, -, cQ, DQ, -⟩ := hQ x (mem_univ x)
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (show 1 < (P x).card by omega) x
  obtain ⟨z, hz, zx⟩ := exists_mem_ne (show 1 < (Q x).card by omega) x
  have fremd {a b : Fin n} (h : Adj f B a b) (k : Adj f C a b) : False :=
    w.bc (Option.some.inj (h.2.symm.trans k.2))
  have b6 := sechs_paare hP (x := x) (y := z) fun h =>
    fremd (DP x xP z h zx.symm) (DQ x xQ z hz zx.symm)
  have c6 := sechs_paare hQ (x := x) (y := y) fun h =>
    fremd (DP x xP y hy yx.symm) (DQ x xQ y h yx.symm)
  let X := (P x ∪ P z) ∪ ((Q x \ {x, z}) ∪ (Q y).erase y)
  have cX : X.card ≤ 9 := by
    have a1 := card_union_le (P x ∪ P z) ((Q x \ {x, z}) ∪ (Q y).erase y)
    have a2 := card_union_le (P x) (P z)
    have a3 := card_union_le (Q x \ {x, z}) ((Q y).erase y)
    have a4 := (hP z (mem_univ z)).2.2.1
    have a5 := card_sdiff_of_subset (insert_subset xQ (singleton_subset_iff.mpr hz))
    have a6 := card_erase_of_mem (hQ y (mem_univ y)).1
    rw [card_pair zx.symm] at a5
    rw [(hQ y (mem_univ y)).2.2.1] at a6
    have : X.card = ((P x ∪ P z) ∪ ((Q x \ {x, z}) ∪ (Q y).erase y)).card := rfl
    omega
  have sub : Q x ∪ Q y ⊆ X := by
    have zz := (hP z (mem_univ z)).1
    intro a ha
    simp only [X, mem_union, mem_sdiff, mem_insert, mem_singleton, mem_erase]
    by_cases h1 : a = x
    · exact .inl (.inl (h1 ▸ xP))
    by_cases h2 : a = z
    · exact .inl (.inr (h2 ▸ zz))
    by_cases h3 : a = y
    · exact .inl (.inl (h3 ▸ hy))
    rcases mem_union.mp ha with h | h
    · exact .inr (.inl ⟨h, by simp [h1, h2]⟩)
    · exact .inr (.inr ⟨h3, h⟩)
  have := w.nicht_beide cX (b6.trans (anz_mono subset_union_left B))
  have := c6.trans (anz_mono sub C)
  omega

/-- **LokalB 24**, given the search on eleven points. -/
theorem lokalB_24_von (kein : KeinElf) : LokalB 24 := by
  rintro ⟨f, R⟩
  obtain ⟨A, B, C, w⟩ := welt R.regeln17 (by omega)
  have k {B C} (w : Welt f A B C) : Zerlegt f C univ :=
    zerlegt (w.symm.lok le_rfl) 8 univ (w.acht le_rfl kein univ) le_rfl (by simp)
  exact w.nicht_zerlegt (k w.symm) (k w)

end Kern.Dritt
