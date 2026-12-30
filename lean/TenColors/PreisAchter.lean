/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisOben

open Finset
namespace Kern
variable {d k r : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {S X W : Finset (Fin d)} {t : Fin k}

theorem EinU.breite (a : EinU c P L H W t) (lebt : PreisLebt c t S)
    (F : Finset (Finset (Fin d))) (inh : ∀ x ∈ F, c x = t ∧ x ⊂ S)
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin d)))) : F.card ≤ 5 := by
  obtain ⟨Y, sy, cy⟩ := lebt
  by_contra! h
  obtain ⟨B, sub, six⟩ := exists_subset_card_eq (show 6 ≤ F.card from h)
  apply a.preis.ganz.unten Y trivial (cy.symm ▸ (mem_sdiff.mp a.rolle).1)
  rw [cy]
  exact ⟨B, six, fun x hx => ⟨(inh x (sub hx)).1, trivial,
    (inh x (sub hx)).2.trans_subset sy⟩, anti.subset (coe_subset.mpr sub)⟩

theorem EinU.rang (a : EinU c P L H W t) (lebt : PreisLebt c t S)
    (lt : r < S.card) (F : Finset (Finset (Fin d)))
    (inh : ∀ x ∈ F, c x = t ∧ x ⊆ S ∧ x.card = r) : F.card ≤ 5 := by
  refine a.breite lebt F (fun x hx => ?_) ?_
  · obtain ⟨e, xs, sz⟩ := inh x hx
    exact ⟨e, echt xs (sz ▸ lt)⟩
  · intro x hx y hy ne xy
    exact ne (eq_of_subset_of_card_le xy (by rw [(inh _ hx).2.2, (inh _ hy).2.2]))

theorem EinU.vier (a : EinU c P L H W t) (sw : S ⊆ W) (s4 : S.card = 4) :
    ∃ p ⊆ S, p.card = 2 ∧ c p ≠ t := by
  by_contra! h
  have tot : ¬ PreisLebt c t S := by
    intro lebt
    have le := a.rang lebt (by omega : 2 < S.card) (powersetCard 2 S) (by
      intro x hx
      obtain ⟨xs, x2⟩ := mem_powersetCard.mp hx
      exact ⟨h x xs x2, xs, x2⟩)
    rw [card_powersetCard, s4] at le
    exact absurd le (by decide)
  have ns : c S ≠ t := fun e => tot ⟨S, Subset.refl _, e⟩
  have rel := a.ausfall (by omega) tot
    (singleton_subset_iff.mpr (a.neu sw (by omega) ns (Subset.refl _)))
  rw [card_singleton] at rel
  omega

theorem EinU.acht_tot (a : EinU c P L H W t) (sw : S ⊆ W) (s8 : S.card = 8) :
    ¬ PreisLebt c t S := by
  intro lebt
  have le := a.rang lebt (by omega : 1 < S.card) (powersetCard 1 S) (by
    intro x hx
    obtain ⟨xs, x1⟩ := mem_powersetCard.mp hx
    exact ⟨a.einer (xs.trans sw) x1, xs, x1⟩)
  rw [card_powersetCard, s8] at le
  exact absurd le (by decide)

theorem EinU.acht (a : EinU c P L H W t) (sw : S ⊆ W) (s8 : S.card = 8)
    (xs : X ⊆ S) (x2 : X.card = 2) (nx : c X ≠ t) :
    c X ∈ L ∨ PreisLebt c (c X) S := by
  by_contra! h
  have tot := a.acht_tot sw s8
  have ns : c S ≠ t := fun e => tot ⟨S, Subset.refl _, e⟩
  have ne : c S ≠ c X := fun e => h.2 ⟨S, Subset.refl _, e⟩
  have fr := insert_subset (a.neu sw (by omega) ns (Subset.refl S))
    (singleton_subset_iff.mpr (a.neu (xs.trans sw) (by omega) nx xs))
  have del : ({c X, t} : Finset (Fin k)) ⊆ (H ∪ {c S, c X}) \ L := by
    refine insert_subset (mem_sdiff.mpr ⟨mem_union_right _ (by simp), h.1⟩) ?_
    exact singleton_subset_iff.mpr (mem_sdiff.mpr
      ⟨mem_union_left _ (mem_sdiff.mp a.rolle).1, (mem_sdiff.mp a.rolle).2⟩)
  have rel := a.preis.verlust (by omega : 0 < S.card) fr del (by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact h.2
    · rw [mem_singleton.mp hi]
      exact tot)
  rw [card_insert_of_notMem (by simpa using nx), card_singleton,
    card_insert_of_notMem (by simpa using ne), card_singleton] at rel
  omega

theorem EinU.acht_rang (a : EinU c P L H W t) (sw : S ⊆ W) (s8 : S.card = 8)
    (xs : X ⊆ S) (x2 : X.card = 2) (nx : c X ≠ t) (lo : 2 < r) (hi : r < 8)
    (F : Finset (Finset (Fin d)))
    (inh : ∀ x ∈ F, c x = c X ∧ X ⊆ x ∧ x ⊆ S ∧ x.card = r) : F.card ≤ 5 := by
  by_contra! h
  have six : Sechs c (c X) fun x => X ⊂ x ∧ x ⊂ S := by
    apply sechs_ebene (r := r) (show 6 ≤ F.card from h)
    · intro x hx
      obtain ⟨e, low, high, size⟩ := inh x hx
      exact ⟨e, echt low (by omega), echt high (by omega)⟩
    · exact fun x hx => (inh x hx).2.2.2
  rcases a.acht sw s8 xs x2 nx with alt | ⟨Y, sy, cy⟩
  · exact a.preis.ganz.oben X trivial alt (six.mono fun _ hx => ⟨trivial, hx.1⟩)
  · exact a.preis.ganz.frei X Y trivial trivial cy.symm
      (six.mono fun _ hx => ⟨trivial, hx.1, hx.2.trans_subset sy⟩)

theorem EinU.drei_grenze (a : EinU c P L H W t) (gross : 8 ≤ W.card)
    (xw : X ⊆ W) (x2 : X.card = 2) (nx : c X ≠ t) :
    ((band X W 3).filter fun z => c z ≠ t).card ≤ 5 := by
  by_contra! h
  obtain ⟨B, sub, six⟩ := exists_subset_card_eq (show 6 ≤ _ from h)
  have mem (z) (hz : z ∈ B) : X ⊆ z ∧ z ⊆ W ∧ z.card = 3 ∧ c z ≠ t := by
    obtain ⟨b, ne⟩ := mem_filter.mp (sub hz)
    exact ⟨(mem_band.mp b).1, (mem_band.mp b).2.1, (mem_band.mp b).2.2, ne⟩
  have klein : (X ∪ B.biUnion (· \ X)).card ≤ 8 := by
    refine (card_union_le _ _).trans ?_
    have : (B.biUnion (· \ X)).card ≤ B.card * 1 := card_biUnion_le_card_mul _ _ _ fun z hz => by
      rw [card_sdiff_of_subset (mem z hz).1, (mem z hz).2.2.1, x2]
    omega
  have w : X ∪ B.biUnion (· \ X) ⊆ W := by
    refine union_subset xw ?_
    intro i hi
    obtain ⟨z, hz, h⟩ := mem_biUnion.mp hi
    exact (mem z hz).2.1 (mem_sdiff.mp h).1
  obtain ⟨S, le, sw, s8⟩ := exists_subsuperset_card_eq w klein gross
  have five := a.acht_rang sw s8 (subset_union_left.trans le) x2 nx
    (by decide : 2 < 3) (by decide) B (by
      intro z hz
      obtain ⟨xz, zw, z3, nz⟩ := mem z hz
      refine ⟨a.dreier zw z3 xz x2 nx nz, xz, ?_, z3⟩
      intro i hi
      by_cases ix : i ∈ X
      · exact le (mem_union_left _ ix)
      · exact le (mem_union_right _ (mem_biUnion.mpr ⟨z, hz, mem_sdiff.mpr ⟨hi, ix⟩⟩)))
  omega

end Kern
