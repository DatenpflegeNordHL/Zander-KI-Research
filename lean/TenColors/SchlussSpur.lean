/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.SchlussZwei

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {X Y S W Z : Finset (Fin d)} {R B i : Fin k}

theorem ObererPreis.paar_teil {n : ℕ} (a : ObererPreis c P L H)
    {e : Fin n ↪ Fin d} (out : ∀ i, e i ∉ X) :
    Geschlossen (teil c X e) P (insert (c X) H) L := by
  refine a.ganz.ganz_teil out (insert_subset (a.ganz.farben X trivial) a.ganz.teilL)
    a.ganz.teilH (fun z _ => a.ganz.farben z trivial) ?_
  intro t ht
  rcases mem_insert.mp ht with rfl | old
  · exact .inr ⟨_, Subset.refl _, rfl⟩
  · exact .inl old

theorem preis_paar_e (m : KleinsterPreisfehler c P L H) (p : NeuU (dual c) H X) :
    preisE d P L H < 350 := by
  have hd := preis_dimension m.hoch
  have x2 := p.zwei
  obtain ⟨e, out, _, _⟩ := koordinaten (subset_univ X) (n := d-2)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have st := m.oben.paar_teil out
  have rel := m.kleiner (by omega : d-2 < d) st.dual
  rw [preis_listen _ st.teilH st.teilL, card_insert_of_notMem p.neu] at rel
  rw [preis_listen _ m.ganz.teilL m.ganz.teilH]
  omega

private theorem umlegen {α : Type} {T A D : Finset (Fin k)} (g : Geschlossen c P A L)
    (sub : T ⊆ A ∩ L) (dt : D ⊆ T)
    (I : Finset α) (K : α → Finset (Fin d) → Prop)
    (kette : ∀ i ∈ I, ∀ x y, K i x → K i y → x ⊆ y ∨ y ⊆ x)
    (deckt : ∀ x, c x ∈ T → ∃ i ∈ I, K i x)
    (platz : I.card ≤ (T \ D).card * 5) :
    ∃ b : Finset (Fin d) → Fin k, Geschlossen b (P \ D) (A \ D) (L \ D) := by
  classical
  obtain ⟨p,hp⟩ := preis_ordnungen g
  let J := ((A ∩ L) \ T) ×ˢ (univ : Finset (Fin 5))
  let C := fun (w : Fin k × Fin 5) (x : Finset (Fin d)) => cut (p w) x.card = x
  refine preis_umteilen g (dt.trans sub) (I.disjSum J) (Sum.elim K C) ?_ ?_ ?_
  · rintro (i|i) hi x y hx hy
    · exact kette i (inl_mem_disjSum.mp hi) x y hx hy
    · change cut (p i) x.card = x at hx
      change cut (p i) y.card = y at hy
      rcases le_total x.card y.card with le|le
      · exact .inl (hx ▸ hy ▸ cut_mono (p i) le)
      · exact .inr (hy ▸ hx ▸ cut_mono (p i) le)
  · intro x hx
    by_cases h : c x ∈ T
    · obtain ⟨i,hi,hit⟩ := deckt x h
      exact ⟨.inl i,inl_mem_disjSum.mpr hi,hit⟩
    · obtain ⟨i,hit⟩ := hp x hx
      exact ⟨.inr (c x,i),inr_mem_disjSum.mpr (mem_product.mpr
        ⟨mem_sdiff.mpr ⟨hx,h⟩,mem_univ _⟩),hit⟩
  · simp only [card_disjSum,J,card_product,card_univ,Fintype.card_fin]
    have := card_sdiff_add_card_eq_card dt
    have := card_sdiff_add_card_eq_card (dt.trans sub)
    have := card_sdiff_add_card_eq_card sub
    omega

theorem preis_spur (m : KleinsterPreisfehler c P L H) (t5 : 5 ≤ (L ∩ H).card) :
    ∃ (I : Finset (Fin k × Fin 5)) (p : Fin k × Fin 5 → Equiv.Perm (Fin d)),
      I.card = 5 * (L ∩ H).card ∧
      ∀ X, NeuU (dual c) H X → ∀ x ∉ X,
        5 * ((L ∩ H).card - 5) < (I.filter fun w => ∀ y ∈ X, p w y < p w x).card := by
  obtain ⟨p,hp⟩ := preis_ordnungen m.oben.ganz
  let T := H ∩ L
  let I := T ×ˢ (univ : Finset (Fin 5))
  have te : T = L ∩ H := inter_comm _ _
  refine ⟨I,p,by simp [I,te,mul_comm],?_⟩
  intro X neu x hx
  by_contra! h
  have x2 := neu.zwei
  have hd := preis_dimension m.hoch
  have sub : X ⊆ ({x}ᶜ : Finset (Fin d)) := by
    intro y hy
    exact mem_compl.mpr fun a => hx (mem_singleton.mp a ▸ hy)
  obtain ⟨e,out,top,_⟩ := koordinaten sub (n := d-3)
    (by rw [card_compl,card_singleton,Fintype.card_fin]; omega)
  let Z (z : Finset (Fin (d-3))) := X ∪ z.map e
  let K := fun w z => cut (p w) (Z z).card = Z z
  let J := I.filter fun w => ∀ y ∈ X, p w y < p w x
  have kette : ∀ w ∈ J, ∀ a b, K w a → K w b → a ⊆ b ∨ b ⊆ a := by
    intro w _ a b ha hb
    unfold K at ha hb
    suffices Z a ⊆ Z b ∨ Z b ⊆ Z a from
      this.imp (hebung_sub out).mp (hebung_sub out).mp
    rcases le_total (Z a).card (Z b).card with l | l
    · exact .inl (ha ▸ hb ▸ cut_mono (p w) l)
    · exact .inr (hb ▸ ha ▸ cut_mono (p w) l)
  have deckt : ∀ z, teil (dual c) X e z ∈ T → ∃ w ∈ J, K w z := by
    intro z ht
    obtain ⟨i,hit⟩ := hp (Z z) ht
    let w := (dual c (Z z),i)
    refine ⟨w,mem_filter.mpr ⟨mem_product.mpr ⟨ht,mem_univ _⟩,?_⟩,hit⟩
    intro y hy
    have bound : Z z ⊆ ({x}ᶜ : Finset (Fin d)) := by
      rw [← top]
      exact union_subset_union (Subset.refl _) (map_subset_map.mpr (subset_univ z))
    have no : x ∉ Z z := fun a => mem_compl.mp (bound a) (mem_singleton_self _)
    have yes : y ∈ Z z := mem_union_left _ hy
    have q : (p w y).val < (Z z).card := mem_cut.mp (hit.symm ▸ yes)
    have r : ¬ (p w x).val < (Z z).card := fun h => no (hit ▸ mem_cut.mpr h)
    exact show (p w y).val < (p w x).val from q.trans_le (le_of_not_gt r)
  obtain ⟨D,dt,d5⟩ := exists_subset_card_eq (show 5 ≤ T.card by rw [te]; omega)
  have platz : J.card ≤ (T \ D).card * 5 := by
    rw [card_sdiff_of_subset dt,te,d5,mul_comm]
    exact h
  have al : T ⊆ insert (dual c X) H ∩ L :=
    inter_subset_inter (subset_insert _ _) (Subset.refl _)
  obtain ⟨_,st⟩ := umlegen (m.oben.paar_teil out) al dt J K kette deckt platz
  have rel := m.kleiner (by omega : d-3 < d) st.dual
  have hi := m.hoch
  rw [preis_listen _ st.teilH st.teilL] at rel
  rw [preis_listen _ m.ganz.teilL m.ganz.teilH] at hi
  have h1 := card_sdiff_add_card_eq_card (dt.trans (al.trans inter_subset_left))
  rw [card_insert_of_notMem neu.neu] at h1
  have dl : D ⊆ L := dt.trans inter_subset_right
  have := card_sdiff_add_card_eq_card dl
  have := card_sdiff_add_card_eq_card (dl.trans m.ganz.teilL)
  omega

end Kern
