/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisVerlust

open Finset
namespace Kern
variable {d n k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {S : Finset (Fin d)} {e : Finset (Fin n) ↪o Finset (Fin d)}

theorem Sechs.einbettung {t : Fin k} {Q : Finset (Fin n) → Prop}
    {R : Finset (Fin d) → Prop} (s : Sechs (c ∘ e) t Q)
    (qr : ∀ z, Q z → R (e z)) : Sechs c t R := by
  obtain ⟨B, size, mem, anti⟩ := s
  refine ⟨B.image e, by rw [card_image_of_injective _ e.injective, size], ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨(mem y hy).1, qr y (mem y hy).2⟩
  · intro x hx y hy ne sub
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact anti ha hb (fun eq => ne (congrArg e eq)) (e.le_iff_le.mp sub)

theorem Auf.ganz_einbettung (g : Geschlossen c P L H)
    {R A : Finset (Fin k)} (ar : A ⊆ R) (hr : H ⊆ R)
    (dom : ∀ x, c (e x) ∈ R)
    (lo : ∀ t ∈ A, t ∈ L ∨ ∃ x, x ⊆ e ∅ ∧ c x = t) :
    Geschlossen (c ∘ e) R A H := by
  have ueber {z : Finset (Fin n)} (hz : Offen z) : e ∅ ⊂ e z :=
    e.lt_iff_lt.mpr (empty_ssubset.mpr (ne_empty_iff_nonempty.mp hz.1))
  refine ⟨ar, hr, fun x _ => dom x, ?_, ?_, ?_, ?_⟩
  · intro a b _ _ eq s
    exact g.frei _ _ trivial trivial eq (s.einbettung fun _ h =>
      ⟨trivial, e.lt_iff_lt.mpr h.2.1, e.lt_iff_lt.mpr h.2.2⟩)
  · intro b _ l s
    rcases lo _ l with old | ⟨x, xs, eq⟩
    · exact g.unten _ trivial old (s.einbettung fun _ h => ⟨trivial, e.lt_iff_lt.mpr h.2⟩)
    · refine g.frei x (e b) trivial trivial eq ?_
      rw [eq]
      exact (s.innen (c := c ∘ e) (fun _ _ => rfl)).einbettung fun _ h =>
        ⟨trivial, xs.trans_ssubset (ueber h.1), e.lt_iff_lt.mpr h.2.2⟩
  · intro a _ u s
    exact g.oben _ trivial u (s.einbettung fun _ h => ⟨trivial, e.lt_iff_lt.mpr h.2⟩)
  · intro t l u s
    rcases lo t l with old | ⟨x, xs, rfl⟩
    · exact g.beide _ old u (s.einbettung fun _ _ => trivial)
    · exact g.oben x trivial u
        ((s.innen (c := c ∘ e) (fun _ _ => rfl)).einbettung fun _ h =>
          ⟨trivial, xs.trans_ssubset (ueber h.1)⟩)

theorem Auf.bildpreis (g : Geschlossen c P L H) (boden : S ⊆ e ∅)
    {G D : Finset (Fin k)} (fr : G ⊆ preisFrueh c L S)
    (del : D ⊆ (L ∪ G) \ H) (weg : ∀ x, c (e x) ∉ D) :
    Geschlossen (c ∘ e) (P \ D) ((L ∪ G) \ D) H ∧
    (P \ D).card + D.card = P.card ∧
    ((L ∪ G) \ D).card + D.card = L.card + G.card := by
  have früh (t) (ht : t ∈ G) : (∃ x, x ⊆ S ∧ c x = t) ∧ t ∉ L := by
    obtain ⟨im, no⟩ := mem_sdiff.mp (fr ht)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp im
    exact ⟨⟨x, mem_powerset.mp hx, rfl⟩, no⟩
  have lp : L ∪ G ⊆ P := by
    refine union_subset g.teilL ?_
    intro t ht
    obtain ⟨x, _, rfl⟩ := (früh t ht).1
    exact g.farben x trivial
  have hr : H ⊆ P \ D := fun _ h =>
    mem_sdiff.mpr ⟨g.teilH h, fun hd => (mem_sdiff.mp (del hd)).2 h⟩
  have dl : D ⊆ L ∪ G := del.trans sdiff_subset
  have dis : Disjoint L G := disjoint_left.mpr fun t ht hg => (früh t hg).2 ht
  refine ⟨g.ganz_einbettung (sdiff_subset_sdiff lp (Subset.refl _)) hr
      (fun x => mem_sdiff.mpr ⟨g.farben _ trivial, weg x⟩) ?_,
    card_sdiff_add_card_eq_card (dl.trans lp), ?_⟩
  · intro t ht
    rcases mem_union.mp (mem_sdiff.mp ht).1 with h | h
    · exact .inl h
    · obtain ⟨x, xs, eq⟩ := (früh t h).1
      exact .inr ⟨x, xs.trans boden, eq⟩
  · rw [card_sdiff_add_card_eq_card dl, card_union_of_disjoint dis]

end Kern
