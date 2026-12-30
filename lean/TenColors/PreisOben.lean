/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisBild
import TenColors.PreisSchmal

open Finset
namespace Kern
variable {d n k : ℕ} {c : Finset (Fin d) → Fin k} {P L H G D : Finset (Fin k)}
  {S X W : Finset (Fin d)} {t : Fin k}

structure ObererPreis (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k)) : Prop where
  ganz : Geschlossen c P H L
  hoch : 333 ≤ preisE d P L H
  klein : ∀ (S : Finset (Fin d)), S ≠ ∅ → ∀ n, d = n + S.card →
    ∀ e : Fin n ↪ Fin d, (∀ i, e i ∉ S) →
      ∀ R B, Geschlossen (teil c S e) R B L → preisE n R L B < 333

theorem KleinsterPreisfehler.oben (m : KleinsterPreisfehler c P L H) :
    ObererPreis (dual c) P L H := by
  refine ⟨m.ganz.dual, m.hoch, ?_⟩
  intro S ne n dim e _ R B st
  have pos := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
  exact m.kleiner (by omega : n < d) st.dual

def PreisLebt (c : Finset (Fin d) → Fin k) (t : Fin k) (S : Finset (Fin d)) : Prop :=
  ∃ Y, S ⊆ Y ∧ c Y = t

theorem ObererPreis.verlust (o : ObererPreis c P L H) (pos : 0 < S.card)
    (fr : G ⊆ preisFrueh c H S) (del : D ⊆ (H ∪ G) \ L)
    (weg : ∀ i ∈ D, ¬ PreisLebt c i S) :
    145 * D.card + 111 * G.card < 64 * S.card := by
  have sd := card_le_univ S
  rw [Fintype.card_fin] at sd
  let n := d - S.card
  have dim : d = n + S.card := by unfold n; omega
  obtain ⟨p, out, _, _⟩ := koordinaten (subset_univ S) (n := n)
    (by rw [card_univ, Fintype.card_fin]; omega)
  let e : Finset (Fin n) ↪o Finset (Fin d) :=
    { toFun := fun x => S ∪ x.map p
      inj' := fun {_ _} eq => Subset.antisymm ((hebung_sub out).mp (Eq.subset eq))
        ((hebung_sub out).mp (Eq.subset eq.symm))
      map_rel_iff' := hebung_sub out }
  have weg' (x) : c (e x) ∉ D := fun h =>
    weg _ h ⟨e x, subset_union_left, rfl⟩
  obtain ⟨st, pc, hc⟩ := o.ganz.bildpreis (show S ⊆ e ∅ from subset_union_left) fr del weg'
  have rel := o.klein S (card_pos.mp pos).ne_empty n dim p out _ _ st
  have hi := o.hoch
  rw [preis_listen _ st.teilH st.teilL] at rel
  rw [preis_listen _ o.ganz.teilH o.ganz.teilL] at hi
  omega

theorem preis_ohne_T (g : Geschlossen c P H L) (gross : n + 5 * (L ∩ H).card ≤ d)
    (pos : 0 < n) :
    ∃ W : Finset (Fin d), W.card = n ∧
      ∀ X ⊆ W, 0 < X.card → c X ∉ H ∩ L := by
  obtain ⟨p, hp⟩ := preis_ordnungen g
  let z : Fin d := ⟨0, by omega⟩
  let I := (H ∩ L) ×ˢ (univ : Finset (Fin 5))
  let D := I.image fun w => (p w).symm z
  have le : D.card ≤ (L ∩ H).card * 5 := by
    refine card_image_le.trans_eq ?_
    simp only [I, card_product, card_univ, Fintype.card_fin, inter_comm H L]
  have size := le_card_sdiff D univ
  rw [card_univ, Fintype.card_fin] at size
  obtain ⟨W, sub, wn⟩ := exists_subset_card_eq (show n ≤ (univ \ D).card by omega)
  refine ⟨W, wn, ?_⟩
  intro X xw xp ht
  obtain ⟨i, eq⟩ := hp X ht
  let w := (c X, i)
  have mem : (p w).symm z ∈ X := by
    have a : (p w).symm z ∈ cut (p w) X.card := by
      rw [mem_cut, Equiv.apply_symm_apply]
      exact xp
    exact (show cut (p w) X.card = X from eq) ▸ a
  exact (mem_sdiff.mp (sub (xw mem))).2
    (mem_image.mpr ⟨w, mem_product.mpr ⟨ht, mem_univ _⟩, rfl⟩)

structure EinU (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k))
    (W : Finset (Fin d)) (t : Fin k) : Prop where
  preis : ObererPreis c P L H
  rolle : t ∈ H \ L
  rein : ∀ X ⊆ W, 0 < X.card → c X ∈ H → c X = t

theorem EinU.neu (a : EinU c P L H W t) (xw : X ⊆ W) (pos : 0 < X.card)
    (ne : c X ≠ t) (xs : X ⊆ S) : c X ∈ preisFrueh c H S :=
  mem_sdiff.mpr ⟨mem_image.mpr ⟨X, mem_powerset.mpr xs, rfl⟩,
    fun h => ne (a.rein X xw pos h)⟩

theorem EinU.einer (a : EinU c P L H W t) (xw : X ⊆ W) (one : X.card = 1) :
    c X = t := by
  by_contra ne
  have fr := a.neu xw (by omega) ne (Subset.refl X)
  have r := a.preis.verlust (by omega : 0 < X.card) (singleton_subset_iff.mpr fr)
    (empty_subset _) (by simp)
  rw [card_empty, card_singleton] at r
  omega

theorem EinU.dreier (a : EinU c P L H W t) (sw : S ⊆ W) (s3 : S.card = 3)
    (xs : X ⊆ S) (x2 : X.card = 2) (nx : c X ≠ t) (ns : c S ≠ t) : c S = c X := by
  by_contra ne
  have fr := insert_subset (a.neu sw (by omega) ns (Subset.refl S))
    (singleton_subset_iff.mpr (a.neu (xs.trans sw) (by omega) nx xs))
  have r := a.preis.verlust (by omega : 0 < S.card) fr (empty_subset _) (by simp)
  rw [card_empty, card_insert_of_notMem (by simpa using ne), card_singleton] at r
  omega

theorem EinU.ausfall (a : EinU c P L H W t) (pos : 0 < S.card)
    (tot : ¬ PreisLebt c t S) (fr : G ⊆ preisFrueh c H S) :
    145 + 111 * G.card < 64 * S.card := by
  have r := a.preis.verlust pos fr (singleton_subset_iff.mpr
    (mem_sdiff.mpr ⟨mem_union_left G (mem_sdiff.mp a.rolle).1, (mem_sdiff.mp a.rolle).2⟩))
    (by simpa using tot)
  simpa using r

theorem EinU.fuenfer (a : EinU c P L H W t) (sw : S ⊆ W) (s5 : S.card = 5)
    (xs : X ⊆ S) (x2 : X.card = 2) (nx : c X ≠ t) (tot : ¬ PreisLebt c t S) :
    c S = c X := by
  have ns : c S ≠ t := fun e => tot ⟨S, Subset.refl _, e⟩
  by_contra ne
  have fr := insert_subset (a.neu sw (by omega) ns (Subset.refl S))
    (singleton_subset_iff.mpr (a.neu (xs.trans sw) (by omega) nx xs))
  have r := a.ausfall (by omega) tot fr
  rw [card_insert_of_notMem (by simpa using ne), card_singleton] at r
  omega

end Kern
