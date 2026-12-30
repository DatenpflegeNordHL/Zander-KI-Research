/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisVerlust

open Finset
namespace Kern
variable {d n k : ℕ} {c g : Finset (Fin d) → Fin k} {P L H D : Finset (Fin k)}

private theorem neu_schmal (st : Geschlossen c P L H) (sub : D ⊆ L ∩ H)
    (namen : ∀ x, (c x ∉ L ∩ H ∧ g x = c x) ∨ g x ∈ (L ∩ H) \ D)
    (schmal : ∀ t ∈ L ∩ H, ¬ Sechs g t (fun _ => True)) :
    Geschlossen g (P \ D) (L \ D) (H \ D) := by
  have alt {t} (nt : t ∉ L ∩ H) {x} (hit : g x = t) : c x = t := by
    rcases namen x with hh | hh
    · exact hh.2.symm.trans hit
    · exact (nt (hit ▸ (mem_sdiff.mp hh).1)).elim
  have rueck {t} (nt : t ∉ L ∩ H) {Q} (s : Sechs g t Q) : Sechs c t Q := by
    obtain ⟨B, size, mem, anti⟩ := s
    exact ⟨B, size, fun x hx => ⟨alt nt (mem x hx).1, (mem x hx).2⟩, anti⟩
  refine ⟨sdiff_subset_sdiff st.teilL (Subset.refl _),
    sdiff_subset_sdiff st.teilH (Subset.refl _), ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    rcases namen x with ⟨no, eq⟩ | h
    · rw [eq]
      exact mem_sdiff.mpr ⟨st.farben x trivial, fun m => no (sub m)⟩
    · obtain ⟨mem, no⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨st.teilL (mem_inter.mp mem).1, no⟩
  · intro a b _ _ eq s
    by_cases t : g a ∈ L ∩ H
    · exact schmal _ t (s.mono fun _ _ => trivial)
    have ca := alt t (x := a) rfl
    refine st.frei a b trivial trivial (ca.trans (alt t eq.symm).symm) ?_
    rw [ca]
    exact rueck t s
  · intro b _ l s
    by_cases t : g b ∈ L ∩ H
    · exact schmal _ t (s.mono fun _ _ => trivial)
    apply st.unten b trivial <;> rw [alt t (x := b) rfl]
    · exact (mem_sdiff.mp l).1
    · exact rueck t s
  · intro a _ h s
    by_cases t : g a ∈ L ∩ H
    · exact schmal _ t (s.mono fun _ _ => trivial)
    apply st.oben a trivial <;> rw [alt t (x := a) rfl]
    · exact (mem_sdiff.mp h).1
    · exact rueck t s
  · intro t l h
    exact schmal t (mem_inter.mpr ⟨(mem_sdiff.mp l).1, (mem_sdiff.mp h).1⟩)

theorem preis_umteilen (st : Geschlossen c P L H) (sub : D ⊆ L ∩ H)
    {α : Type} (I : Finset α) (K : α → Finset (Fin d) → Prop)
    (kette : ∀ i ∈ I, ∀ x y, K i x → K i y → x ⊆ y ∨ y ⊆ x)
    (deckt : ∀ x, c x ∈ L ∩ H → ∃ i ∈ I, K i x)
    (platz : I.card ≤ ((L ∩ H) \ D).card * 5) :
    ∃ g : Finset (Fin d) → Fin k, Geschlossen g (P \ D) (L \ D) (H \ D) := by
  classical
  let R := (L ∩ H) \ D
  obtain ⟨f⟩ : Nonempty (↥I ↪ ↥R × Fin 5) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]; exact platz)
  have pick (x) : ∃ w : Fin k × Fin 5, (c x ∉ L ∩ H ∧ w.1 = c x) ∨
      ∃ i : ↥I, K i.val x ∧ (f i).1.val = w.1 ∧ (f i).2 = w.2 := by
    by_cases old : c x ∈ L ∩ H
    · obtain ⟨i, hi, hx⟩ := deckt x old
      let a : ↥I := ⟨i, hi⟩
      exact ⟨((f a).1.val, (f a).2), .inr ⟨a, hx, rfl, rfl⟩⟩
    · exact ⟨(c x, 0), .inl ⟨old, rfl⟩⟩
  choose w hw using pick
  let g := fun x => (w x).1
  refine ⟨g, neu_schmal st sub ?_ ?_⟩
  · intro x
    rcases hw x with old | ⟨i, _, eq, _⟩
    · exact .inl old
    · exact .inr (show (w x).1 ∈ R from eq ▸ (f i).1.property)
  · rintro t ht ⟨B, size, mem, anti⟩
    have chain (x) (hx : x ∈ B) :
        ∃ i : ↥I, K i.val x ∧ (f i).1.val = t ∧ (f i).2 = (w x).2 := by
      rcases hw x with ⟨nt, eq⟩ | ⟨i, hit, eq, slot⟩
      · exact (nt ((eq.symm.trans (mem x hx).1).symm ▸ ht)).elim
      · exact ⟨i, hit, eq.trans (mem x hx).1, slot⟩
    obtain ⟨x, hx, y, hy, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := B) (t := (univ : Finset (Fin 5))) (f := fun z => (w z).2)
      (by rw [card_univ, Fintype.card_fin, size]; decide) (fun _ _ => mem_univ _)
    obtain ⟨i, ix, it, sx⟩ := chain x hx
    obtain ⟨j, jy, jt, sy⟩ := chain y hy
    have ij : i = j := f.injective (Prod.ext (Subtype.ext (it.trans jt.symm))
      (sx.trans (same.trans sy.symm)))
    subst j
    exact (kette i.val i.property x y ix jy).elim (anti hx hy ne) (anti hy hx ne.symm)

theorem preis_t_einsparung (m : KleinsterPreisfehler c P L H)
    (sub : D ⊆ L ∩ H) (dim : d = n + 2)
    {g : Finset (Fin n) → Fin k} (neu : Geschlossen g (P \ D) (L \ D) (H \ D)) :
    preisE d P L H - 333 + 17 * (D.card : ℤ) < 128 := by
  have rel := m.kleiner (by omega : n < d) neu
  rw [preis_listen _ neu.teilL neu.teilH] at rel
  rw [preis_listen _ m.ganz.teilL m.ganz.teilH]
  have dl : D ⊆ L := sub.trans inter_subset_left
  have dh : D ⊆ H := sub.trans inter_subset_right
  have := card_sdiff_add_card_eq_card dl
  have := card_sdiff_add_card_eq_card dh
  have := card_sdiff_add_card_eq_card (dl.trans m.ganz.teilL)
  omega

end Kern
