/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisMinimal

open Finset
namespace Kern
variable {d n k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {S : Finset (Fin d)} {e : Fin n ↪ Fin d}

theorem Auf.ganz_teil (g : Geschlossen c P L H) (out : ∀ i, e i ∉ S)
    {R A : Finset (Fin k)} (ar : A ⊆ R) (hr : H ⊆ R)
    (dom : ∀ x, S ⊆ x → c x ∈ R)
    (lo : ∀ t ∈ A, t ∈ L ∨ ∃ x, x ⊆ S ∧ c x = t) :
    Geschlossen (teil c S e) R A H := by
  have ueber {z : Finset (Fin n)} (hz : Offen z) : S ⊂ S ∪ z.map e := by
    have r := (hebung_ssub out (a := ∅) (b := z)).mpr
      (empty_ssubset.mpr (ne_empty_iff_nonempty.mp hz.1))
    simpa using r
  refine ⟨ar, hr, fun _ _ => dom _ subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro a b _ _ eq s
    exact g.frei _ _ trivial trivial eq (s.heben out fun _ h =>
      ⟨trivial, (hebung_ssub out).mpr h.2.1, (hebung_ssub out).mpr h.2.2⟩)
  · intro b _ l s
    rcases lo _ l with old | ⟨x, xs, eq⟩
    · exact g.unten _ trivial old (s.heben out fun _ h => ⟨trivial, (hebung_ssub out).mpr h.2⟩)
    · refine g.frei x _ trivial trivial eq ?_
      rw [eq]
      exact (s.innen (c := teil c S e) (fun _ _ => rfl)).heben out fun _ h =>
        ⟨trivial, xs.trans_ssubset (ueber h.1), (hebung_ssub out).mpr h.2.2⟩
  · intro a _ u s
    exact g.oben _ trivial u (s.heben out fun _ h => ⟨trivial, (hebung_ssub out).mpr h.2⟩)
  · intro t l u s
    rcases lo t l with old | ⟨x, xs, rfl⟩
    · exact g.beide _ old u (s.heben out fun _ _ => trivial)
    · exact g.oben x trivial u
        ((s.innen (c := teil c S e) (fun _ _ => rfl)).heben out fun _ h =>
          ⟨trivial, xs.trans_ssubset (ueber h.1)⟩)

theorem Auf.ganz_alt (g : Geschlossen c P L H) (out : ∀ i, e i ∉ S) :
    Geschlossen (teil c S e) P L H :=
  g.ganz_teil out g.teilL g.teilH (fun x _ => g.farben x trivial) (fun _ h => .inl h)

def preisFehlt (c : Finset (Fin d) → Fin k) (L H : Finset (Fin k)) (S : Finset (Fin d)) :=
  (L \ H) \ ((univ.filter fun x => S ⊆ x).image c)

def preisFrueh (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (S : Finset (Fin d)) :=
  S.powerset.image c \ L

theorem preis_verlust_exakt (m : KleinsterPreisfehler c P L H) (ne : S ≠ ∅) :
    preisE d P L H - 333 +
      128 * (((preisFehlt c L H S).card : ℤ) + (preisFrueh c L S).card) < 64 * (S.card : ℤ) := by
  let D := preisFehlt c L H S
  let G := preisFrueh c L S
  have dl : D ⊆ L := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have dp := dl.trans m.ganz.teilL
  have hr : H ⊆ P \ D := by
    intro t ht
    exact mem_sdiff.mpr ⟨m.ganz.teilH ht, fun hd => (mem_sdiff.mp (mem_sdiff.mp hd).1).2 ht⟩
  have dom : ∀ x, S ⊆ x → c x ∈ P \ D := by
    intro x sx
    refine mem_sdiff.mpr ⟨m.ganz.farben x trivial, fun hd => (mem_sdiff.mp hd).2 ?_⟩
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, sx⟩, rfl⟩
  have fr (t) (ht : t ∈ G) : (∃ x, x ⊆ S ∧ c x = t) ∧ t ∉ L := by
    obtain ⟨im, no⟩ := mem_sdiff.mp ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp im
    exact ⟨⟨x, mem_powerset.mp hx, rfl⟩, no⟩
  have ar : (L \ D) ∪ G ⊆ P \ D := by
    refine union_subset (sdiff_subset_sdiff m.ganz.teilL (Subset.refl _)) ?_
    intro t ht
    obtain ⟨⟨x, _, rfl⟩, no⟩ := fr t ht
    exact mem_sdiff.mpr ⟨m.ganz.farben x trivial, fun hd => no (dl hd)⟩
  have dis : Disjoint (L \ D) G :=
    disjoint_left.mpr fun t ht hg => (fr t hg).2 (mem_sdiff.mp ht).1
  have sd := card_le_univ S
  rw [Fintype.card_fin] at sd
  have pos := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
  obtain ⟨e, out, _, _⟩ := koordinaten (subset_univ S) (n := d - S.card)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have st := m.ganz.ganz_teil out ar hr dom (by
    intro t ht
    rcases mem_union.mp ht with h | h
    · exact .inl (mem_sdiff.mp h).1
    · exact .inr (fr t h).1)
  have rel := m.kleiner (by omega : d - S.card < d) st
  rw [preis_listen _ ar hr, card_union_of_disjoint dis] at rel
  rw [preis_listen _ m.ganz.teilL m.ganz.teilH]
  have := card_sdiff_add_card_eq_card dl
  have := card_sdiff_add_card_eq_card dp
  change _ - 333 + 128 * ((D.card : ℤ) + G.card) < _
  omega

theorem preis_verlust (m : KleinsterPreisfehler c P L H) (ne : S ≠ ∅) :
    2 * ((preisFehlt c L H S).card + (preisFrueh c L S).card) < S.card := by
  have := preis_verlust_exakt m ne
  have := m.hoch
  omega

theorem preis_facette (m : KleinsterPreisfehler c P L H) : preisE d P L H ≤ 396 := by
  have hd := preis_dimension m.hoch
  let x : Fin d := ⟨0, by omega⟩
  have rel := preis_verlust_exakt m (singleton_nonempty x).ne_empty
  rw [card_singleton] at rel
  omega

end Kern
