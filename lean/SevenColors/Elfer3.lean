/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Oben
import SevenColors.Anker3
import SevenColors.Elf

/-! In a counterexample to A(6,3) or A(7,4) some dual singleton is not blue.  Both follow from `Auf.elf`, with the number of colours, the number
of anchors and the dimension `m+8 ≥ 21` as parameters. -/

open Finset
namespace Kern

/-- **All dual singletons blue.**  `vier` excludes four points with only blue dual pairs, `zwei` a
third colour below a dual five-set, `acht` an interval missing blue and the colour of an edge. -/
theorem Auf.elf {m k p : ℕ} (gross : 13 ≤ m) {c : Finset (Fin (m+8)) → Fin k}
    {P L : Finset (Fin k)} (h : Auf (fun x => x ≠ ∅) c P L ∅) (cP : P.card = p+2)
    (vier : Anker (p+1) L.card (m+4)) (zwei : ∀ s, Aus (p+1) (m+3) L.card 2 s)
    (acht : Anker p L.card m) : ¬ EinerOben c := by
  intro E
  have cc (x : Finset (Fin (m+8))) : xᶜ.card = m + 8 - x.card := by
    rw [card_compl, Fintype.card_fin]
  have nl {x : Finset (Fin (m+8))} (a : x.card ≤ 8) : xᶜ ≠ ∅ := compl_nichtleer (by omega)
  have u0 : (univ : Finset (Fin (m+8))) ≠ ∅ := univ_nichtleer (by omega)
  have βL := E.kein_anker h (by omega)
  have cP' : (P.erase (c univ)).card = p+1 := by
    rw [card_erase_of_mem (h.farben _ u0), cP]; rfl
  have LP' : L ⊆ P.erase (c univ) := fun t ht => mem_erase.mpr ⟨fun e => βL (e ▸ ht), h.teilL ht⟩
  -- below a dual five-set all nonblue colours agree
  have palette {F S T : Finset (Fin (m+8))} (cF : F.card = 5) (SF : S ⊆ F) (TF : T ⊆ F)
      (nS : c Sᶜ ≠ c univ) (nT : c Tᶜ ≠ c univ) : c Tᶜ = c Sᶜ := by
    by_contra ne
    have S0 := nl (x := S) (by have := card_le_card SF; omega)
    have T0 := nl (x := T) (by have := card_le_card TF; omega)
    obtain ⟨e, _, _, st⟩ := h.intervall (n := m+3) (P' := P.erase (c univ)) (L' := L)
      (H' := {c Tᶜ, c Sᶜ}) (empty_subset Fᶜ) (by rw [cc, cF, card_empty]; omega) LP'
      (insert_subset (mem_erase.mpr ⟨nT, h.farben _ T0⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨nS, h.farben _ S0⟩)))
      (fun x a b => by
        have x0 : x ≠ ∅ := fun e => by simp [e] at a
        have := card_lt_card b
        rw [cc, cF] at this
        exact ⟨x0, mem_erase.mpr ⟨E.fehlt h x0 (by omega), h.farben x x0⟩⟩)
      (fun t ht => .inl ht) (fun t ht => by
        rcases mem_insert.mp ht with rfl | ht
        · exact .inr ⟨_, T0, rfl, compl_subset_compl.mpr TF⟩
        · exact .inr ⟨_, S0, (mem_singleton.mp ht).symm, compl_subset_compl.mpr SF⟩)
    exact zwei _ k _ _ _ _ st cP' rfl (card_pair ne) rfl
  obtain ⟨Z, _, cZ⟩ := exists_subset_card_eq (show 21 ≤ (univ : Finset (Fin (m+8))).card by
    rw [card_univ, Fintype.card_fin]; omega)
  refine Kern.elf (B := fun x => c xᶜ = c univ) cZ
    (fun S _ cS => h.vierer (m := m+4) βL cP vier cS) ?_ ?_
  · -- at most five on eight points
    intro r hr Q O QO _ cQ cO nQ
    by_contra! big
    obtain ⟨G, Gsub, cG⟩ := exists_subset_card_eq (Nat.succ_le_of_lt big)
    have Q0 := nl (x := Q) (by omega)
    have inf (g) (hg : g ∈ G) : g.card = r ∧ c gᶜ = c Qᶜ ∧ gᶜ ≠ ∅ ∧ gᶜ ⊂ Qᶜ ∧ g ⊆ O := by
      obtain ⟨a, gO⟩ := mem_filter.mp (Gsub hg)
      obtain ⟨a, Qg⟩ := mem_filter.mp a
      obtain ⟨⟨_, cg⟩, ng⟩ := mem_unblau.mp a
      obtain ⟨F, gF, _, cF⟩ := exists_subsuperset_card_eq (subset_univ g)
        (show g.card ≤ 5 by omega) (by rw [card_univ, Fintype.card_fin]; omega)
      refine ⟨cg, palette cF (Qg.trans gF) gF nQ ng, nl (by omega), compl_ssubset_compl.mpr ?_, gO⟩
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Qg, fun e => by rw [e] at cQ; omega⟩
    by_cases l : c Qᶜ ∈ L
    · exact h.unten _ Q0 l (sechs_dual G cG fun g hg =>
        ⟨(inf g hg).1, (inf g hg).2.1, (inf g hg).2.2.1, (inf g hg).2.2.2.1⟩)
    -- otherwise the colour of the edge occurs on or above the dual eight-set
    have treff : ∃ Y, Y ≠ ∅ ∧ Y ⊆ Oᶜ ∧ c Y = c Qᶜ := by
      by_contra! no
      refine h.unter_menge (Y := Oᶜ) (P' := (P.erase (c univ)).erase (c Qᶜ))
        (fun t ht => mem_erase.mpr ⟨fun e => l (e ▸ ht), LP' ht⟩) (fun x x0 xO => ?_) ?_
      · have := card_le_card xO
        rw [cc, cO] at this
        exact mem_erase.mpr ⟨no x (ne_empty_iff_nonempty.mp x0) xO,
          mem_erase.mpr ⟨E.fehlt h x0 (by omega), h.farben x x0⟩⟩
      · rw [card_erase_of_mem (mem_erase.mpr ⟨nQ, h.farben _ Q0⟩), cP', cc, cO]
        exact acht
    obtain ⟨Y, Y0, YO, cY⟩ := treff
    refine h.frei Y _ Y0 Q0 cY ?_
    rw [cY]
    refine sechs_dual G cG fun g hg =>
      ⟨(inf g hg).1, (inf g hg).2.1, (inf g hg).2.2.1, ?_, (inf g hg).2.2.2.1⟩
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨YO.trans (compl_subset_compl.mpr (inf g hg).2.2.2.2), fun e => ?_⟩
    have := card_le_card YO
    rw [e, cc, cc, cO, (inf g hg).1] at this
    omega
  · -- blue sets between a blue five-set and the dual bottom
    intro W _ cW bW F hF anti
    by_contra! big
    obtain ⟨G, GF, cG⟩ := exists_subset_card_eq (Nat.succ_le_of_lt big)
    have s : Sechs (Kern.dual c) (c univ) fun x => x ≠ ∅ ∧ x ⊂ W :=
      ⟨G, cG, fun x hx => hF x (GF hx), anti.subset (coe_subset.mpr GF)⟩
    refine h.frei Wᶜ univ (nl (by omega)) u0 bW ?_
    rw [bW]
    refine s.dual.mono fun y hy => ?_
    have a : Wᶜ ⊂ y := by
      have := compl_ssubset_compl.mpr hy.2
      rwa [compl_compl] at this
    exact ⟨fun e => not_ssubset_empty _ (e ▸ a), a,
      ssubset_univ_iff.mpr fun e => hy.1 (by rw [e, compl_univ])⟩

/-- A(6,3): not all dual singletons have the top colour. -/
theorem blau63 {k : ℕ} {c : Finset (Fin 21) → Fin k}
    {P L : Finset (Fin k)} (h : Auf (fun x => x ≠ ∅) c P L ∅) (hP : P.card = 6)
    (hL : L.card = 3) : ¬ EinerOben c :=
  h.elf (m := 13) (p := 4) le_rfl hP (by rw [hL]; exact anker53) (by rw [hL]; exact fuenf16)
    (by rw [hL]; exact anker43)

/-- A(7,4): not all dual singletons have the top colour. -/
theorem blau74 {k : ℕ} {c : Finset (Fin 23) → Fin k} {P L : Finset (Fin k)}
    (h : Auf (fun x => x ≠ ∅) c P L ∅) (hP : P.card = 7) (hL : L.card = 4) : ¬ EinerOben c :=
  h.elf (m := 15) (p := 5) (by omega) hP (by rw [hL]; exact anker64)
    (by rw [hL]; exact sechs18) (by rw [hL]; exact anker54)

end Kern
