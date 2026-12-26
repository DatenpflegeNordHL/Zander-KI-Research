/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittPunkte
import SevenColors.DrittWelt

/-! # Equality in the point bound forces triangles

`Drei.strikt`: with minimum degree three there are fewer than `3s`
points.  `zerlegt`: exactly `3s` points split into triangles of the colour.  Instead of choosing an
independent set across all triangles, a triangle is found that contains a point of degree two. -/

open Finset
namespace Kern.Dritt
open Neuner (anz)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t : Fin 3}
variable {W : Finset (Fin n)} {s : ℕ}

/-! ### Cubic graphs -/

/-- Exchange: a set `N` whose neighbours in the largest independent set `S` lie in `R`. -/
theorem tausche {S R N : Finset (Fin n)} (SW : S ⊆ W) (ind : Unab f t S)
    (max : ∀ I ⊆ W, Unab f t I → I.card ≤ S.card) (RS : R ⊆ S) (NW : N ⊆ W) (NS : Disjoint N S)
    (iN : Unab f t N) (hN : ∀ x ∈ N, ∀ y ∈ S, Adj f t x y → y ∈ R) : N.card ≤ R.card := by
  classical
  have := max (S \ R ∪ N) (union_subset (sdiff_subset.trans SW) NW) fun x hx y hy a => by
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact ind x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 a
    · exact (mem_sdiff.mp hx).2 (hN y hy x (mem_sdiff.mp hx).1 a.symm)
    · exact (mem_sdiff.mp hy).2 (hN x hx y (mem_sdiff.mp hy).1 a)
    · exact iN x hx y hy a
  rw [card_union_of_disjoint (disjoint_of_subset_left sdiff_subset NS.symm),
    card_sdiff_of_subset RS] at this
  have := card_le_card RS
  omega

/-- A cubic graph without triangles and four-cycles has fewer than `3s` points. -/
theorem kubisch_strikt (dr : OhneDrei f t W) (vr : OhneVier f t W)
    (deg : ∀ v ∈ W, (nb f t W v).card = 3) (h : Hoch f t W s) (ne : W.Nonempty) :
    W.card < 3*s := by
  classical
  by_contra gross
  obtain ⟨S, hS, max⟩ := exists_max_image (W.powerset.filter (Unab f t)) card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, fun x hx => absurd hx (notMem_empty _)⟩⟩
  obtain ⟨SW, ind⟩ := mem_filter.mp hS
  have SW := mem_powerset.mp SW
  have max (I) (hI : I ⊆ W) (u : Unab f t I) : I.card ≤ S.card :=
    max I (mem_filter.mpr ⟨mem_powerset.mpr hI, u⟩)
  have Ss := h S SW ind
  have cA := card_sdiff_add_card_eq_card SW
  let P := (W \ S).filter fun x => (nb f t S x).card ≤ 1
  have eins (x) (hx : x ∈ W \ S) : 1 ≤ (nb f t S x).card := by
    by_contra em
    have em := card_eq_zero.mp (show (nb f t S x).card = 0 by omega)
    obtain ⟨xW, xS⟩ := mem_sdiff.mp hx
    have := max (insert x S) (insert_subset xW SW) (ind.dazu fun y hy a =>
      notMem_empty y (em ▸ mem_nb.mpr ⟨hy, a⟩))
    rw [card_insert_of_notMem xS] at this
    omega
  -- the private neighbours
  have pr (p) (hp : p ∈ P) : ∃ a ∈ S, nb f t S p = {a} := by
    obtain ⟨hp, le⟩ := mem_filter.mp hp
    obtain ⟨a, ha⟩ := card_eq_one.mp (le_antisymm le (eins p hp))
    exact ⟨a, (mem_nb.mp (ha ▸ mem_singleton_self a)).1, ha⟩
  choose! g gS hg using pr
  have PO {p} (hp : p ∈ P) : p ∈ W \ S := (mem_filter.mp hp).1
  have pg {p} (hp : p ∈ P) : Adj f t p (g p) := (mem_nb.mp (hg p hp ▸ mem_singleton_self _)).2
  have nur {p x} (hp : p ∈ P) (hx : x ∈ S) (a : Adj f t p x) : x = g p :=
    mem_singleton.mp (hg p hp ▸ mem_nb.mpr ⟨hx, a⟩)
  have inj : Set.InjOn g P := fun p hp q hq e => by
    by_contra ne
    have := tausche SW ind max (R := {g p}) (N := {p, q}) (singleton_subset_iff.mpr (gS p hp))
      (insert_subset (mem_sdiff.mp (PO hp)).1 (singleton_subset_iff.mpr (mem_sdiff.mp (PO hq)).1))
      (disjoint_left.mpr fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact (mem_sdiff.mp (PO hp)).2
        · rw [mem_singleton.mp hx]; exact (mem_sdiff.mp (PO hq)).2)
      (fun x hx y hy => by
        have k {z} (hz : z ∈ ({p, q} : Finset (Fin n))) : z ∈ nb f t W (g p) := by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_nb.mpr ⟨(mem_sdiff.mp (PO hp)).1, (pg hp).symm⟩
          · rw [mem_singleton.mp hz]
            exact mem_nb.mpr ⟨(mem_sdiff.mp (PO hq)).1, e ▸ (pg hq).symm⟩
        exact dr.nachbarn (SW (gS p hp)) x (k hx) y (k hy))
      fun x hx y hy a => by
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_singleton.mpr (nur hp hy a)
        · rw [mem_singleton.mp hx] at a
          exact mem_singleton.mpr ((nur hq hy a).trans e.symm)
    rw [card_pair ne, card_singleton] at this
    omega
  have PS : P.card ≤ S.card := card_le_card_of_injOn g gS inj
  -- counting the edges between `S` and the rest is sharp
  have dop := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W \ S) (t := S) (Adj f t)
  have ob : ∑ b ∈ S, (bipartiteBelow (Adj f t) (W \ S) b).card ≤ S.card * 3 := by
    refine sum_le_card_nsmul _ _ _ fun b hb =>
      (card_le_card fun x hx => ?_).trans (deg b (SW hb)).le
    obtain ⟨a, c⟩ := mem_filter.mp hx
    exact mem_nb.mpr ⟨(mem_sdiff.mp a).1, c.symm⟩
  have su : ∑ a ∈ W \ S, ((bipartiteAbove (Adj f t) S a).card +
      if (nb f t S a).card ≤ 1 then 1 else 0) =
      ∑ a ∈ W \ S, (bipartiteAbove (Adj f t) S a).card + P.card := by
    rw [sum_add_distrib, show P.card = _ from card_filter _ _]
  have zw (a) (ha : a ∈ W \ S) : 2 ≤ (bipartiteAbove (Adj f t) S a).card +
      if (nb f t S a).card ≤ 1 then 1 else 0 := by
    have p := eins a ha
    have e : (bipartiteAbove (Adj f t) S a).card = (nb f t S a).card := rfl
    rw [e]; split_ifs <;> omega
  have un := card_nsmul_le_sum _ _ 2 zw
  rw [su, smul_eq_mul] at un
  have cP : P.card = S.card := by omega
  have ober (x) (hx : x ∈ W \ S) : (nb f t S x).card ≤ 2 := by
    by_contra q
    have : (∑ _a ∈ W \ S, 2) < ∑ a ∈ W \ S, ((bipartiteAbove (Adj f t) S a).card +
        if (nb f t S a).card ≤ 1 then 1 else 0) := sum_lt_sum zw ⟨x, hx, by
      have e : (bipartiteAbove (Adj f t) S x).card = (nb f t S x).card := rfl
      rw [e]; omega⟩
    rw [su, sum_const, smul_eq_mul] at this
    omega
  have sur (a) (ha : a ∈ S) : ∃ p ∈ P, g p = a := by
    have := surjOn_of_injOn_of_card_le g gS inj cP.ge ha
    obtain ⟨p, hp, e⟩ := this
    exact ⟨p, hp, e⟩
  -- a point `j` of `S` and its three neighbours
  obtain ⟨j, hj⟩ : S.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro e
    have := card_pos.mpr ne
    rw [e, card_empty] at Ss cA PS ob
    rw [e] at cP dop
    simp only [sum_empty] at dop
    have := h ∅ (empty_subset _) (fun x hx => absurd hx (notMem_empty _))
    obtain ⟨v, vW⟩ := ne
    have := max {v} (singleton_subset_iff.mpr vW) fun a ha b hb e =>
      e.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
    rw [e, card_singleton, card_empty] at this
    omega
  obtain ⟨pj, hpj, rfl⟩ := sur j hj
  have jW := SW hj
  have aussen {x} (hx : x ∈ nb f t W (g pj)) : x ∈ W \ S := by
    obtain ⟨xW, a⟩ := mem_nb.mp hx
    exact mem_sdiff.mpr ⟨xW, fun xS => ind _ hj _ xS a⟩
  obtain ⟨q, hq, r, hr, qr⟩ := one_lt_card.mp (show 1 < ((nb f t W (g pj)).erase pj).card by
    have := pred_card_le_card_erase (s := nb f t W (g pj)) (a := pj)
    have := deg _ jW; omega)
  obtain ⟨qp, hq⟩ := mem_erase.mp hq
  obtain ⟨rp, hr⟩ := mem_erase.mp hr
  -- the second neighbour in `S` and its private neighbour
  have zweiter {q} (qp : q ≠ pj) (hq : q ∈ nb f t W (g pj)) : ∃ p ∈ P, g p ≠ g pj ∧
      Adj f t q (g p) ∧ (∀ y ∈ S, Adj f t q y → y = g p ∨ y = g pj) ∧ Adj f t p pj ∧
        ¬ Adj f t q p ∧ ¬ Adj f t q pj := by
    have qO := aussen hq
    obtain ⟨qW, jq⟩ := mem_nb.mp hq
    have two : 1 < (nb f t S q).card := by
      by_contra c
      have hqP : q ∈ P := mem_filter.mpr ⟨qO, by omega⟩
      exact qp (inj hqP hpj (nur hqP hj jq.symm).symm)
    obtain ⟨i, hi, ij⟩ := exists_mem_ne two (g pj)
    obtain ⟨iS, qi⟩ := mem_nb.mp hi
    obtain ⟨p, hp, rfl⟩ := sur i iS
    have pW := (mem_sdiff.mp (PO hp)).1
    have pjW := (mem_sdiff.mp (PO hpj)).1
    have n1 : ¬ Adj f t q p := dr (g p) (SW iS) q qW p pW qi.symm |> fun h a => h a (pg hp).symm
    have n2 : ¬ Adj f t q pj := fun a => dr (g pj) jW q qW pj pjW jq a (pg hpj).symm
    have beide (y) (hy : y ∈ S) (a : Adj f t q y) : y = g p ∨ y = g pj := by
      by_contra c
      push Not at c
      have := card_le_card (show {y, g p, g pj} ⊆ nb f t S q from by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_nb.mpr ⟨hy, a⟩
        · exact mem_nb.mpr ⟨iS, qi⟩
        · exact mem_nb.mpr ⟨hj, jq.symm⟩)
      rw [card_eq_three.mpr ⟨y, g p, g pj, c.1, c.2, ij, rfl⟩] at this
      have := ober q qO
      omega
    refine ⟨p, hp, ij, qi, beide, ?_, n1, n2⟩
    by_contra n3
    have ne1 : p ≠ pj := fun e => ij (by rw [e])
    have ne2 : q ≠ p := fun e => by
      subst e; exact absurd (mem_filter.mp hp).2 (by omega)
    have := tausche SW ind max (R := {g p, g pj}) (N := {q, p, pj})
      (insert_subset iS (singleton_subset_iff.mpr hj)) (by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption) (disjoint_left.mpr fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (mem_sdiff.mp qO).2
        · exact (mem_sdiff.mp (PO hp)).2
        · exact (mem_sdiff.mp (PO hpj)).2) (fun x hx y hy a => by
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact a.ne rfl
        · exact n1 a
        · exact n2 a
        · exact n1 a.symm
        · exact a.ne rfl
        · exact n3 a
        · exact n2 a.symm
        · exact n3 a.symm
        · exact a.ne rfl) fun x hx y hy a => by
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact beide y hy a
        · exact .inl (nur hp hy a)
        · exact .inr (nur hpj hy a)
    rw [card_eq_three.mpr ⟨q, p, pj, ne2, qp, ne1, rfl⟩, card_pair ij] at this
    omega
  obtain ⟨pi, hpi, ij, qi, qb, pij, qpi, qpj⟩ := zweiter qp hq
  obtain ⟨pk, hpk, kj, rk, rb, pkj, rpk, rpj⟩ := zweiter rp hr
  have qO := aussen hq
  have rO := aussen hr
  obtain ⟨qW, jq⟩ := mem_nb.mp hq
  obtain ⟨rW, jr⟩ := mem_nb.mp hr
  have piW := (mem_sdiff.mp (PO hpi)).1
  have pkW := (mem_sdiff.mp (PO hpk)).1
  have pjW := (mem_sdiff.mp (PO hpj)).1
  have ik : g pi ≠ g pk := fun e =>
    vr (g pj) jW (g pi) (SW (gS _ hpi)) q qW r rW (Ne.symm ij) qr jq qi.symm jr (e ▸ rk.symm)
  have pik : pi ≠ pk := fun e => ik (by rw [e])
  have n1 : ¬ Adj f t pi pk := fun a => dr pi piW pk pkW pj pjW a pkj pij
  have n2 : ¬ Adj f t q r := fun a => dr (g pj) jW q qW r rW jq a jr
  have n3 : ¬ Adj f t q pk := fun a => vr q qW pj pjW (g pj) jW pk pkW (fun e => qp e)
    (fun e => (mem_sdiff.mp (PO hpk)).2 (e ▸ hj)) jq.symm (pg hpj) a pkj.symm
  have n4 : ¬ Adj f t r pi := fun a => vr r rW pj pjW (g pj) jW pi piW (fun e => rp e)
    (fun e => (mem_sdiff.mp (PO hpi)).2 (e ▸ hj)) jr.symm (pg hpj) a pij.symm
  have m1 : q ≠ pi := fun e => qpj (e ▸ pij)
  have m2 : q ≠ pk := fun e => qpj (e ▸ pkj)
  have m3 : r ≠ pi := fun e => rpj (e ▸ pij)
  have m4 : r ≠ pk := fun e => rpj (e ▸ pkj)
  have := tausche SW ind max (R := {g pi, g pj, g pk}) (N := {q, r, pi, pk}) (by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact gS _ hpi
    · exact hj
    · exact gS _ hpk) (by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption) (disjoint_left.mpr fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (mem_sdiff.mp qO).2
    · exact (mem_sdiff.mp rO).2
    · exact (mem_sdiff.mp (PO hpi)).2
    · exact (mem_sdiff.mp (PO hpk)).2) (fun x hx y hy a => by
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact a.ne rfl | exact n1 a | exact n2 a | exact n3 a | exact n4 a | exact qpi a |
        exact rpk a | exact n1 a.symm | exact n2 a.symm | exact n3 a.symm | exact n4 a.symm |
        exact qpi a.symm | exact rpk a.symm) fun x hx y hy a => by
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact (qb y hy a).imp id .inl
    · exact .inr ((rb y hy a).symm)
    · exact .inl (nur hpi hy a)
    · exact .inr (.inr (nur hpk hy a))
  rw [card_insert_of_notMem (by simp [qr, m1, m2]), card_insert_of_notMem (by simp [m3, m4]),
    card_pair pik] at this
  have := card_le_three (a := g pi) (b := g pj) (c := g pk)
  omega

end Kern.Dritt
