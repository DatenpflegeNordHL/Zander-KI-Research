/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.SchlussWald

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {X Y S W Z : Finset (Fin d)} {R B i : Fin k}

def OhneT (c : Finset (Fin d) → Fin k) (T : Finset (Fin k)) (S : Finset (Fin d)) :=
  ∀ X ⊆ S, 2 ≤ X.card → c X ∉ T

theorem Auf.marken (g : Geschlossen c P L H) {n : ℕ}
    (E : Finset (Finset (Fin d))) (two : ∀ X ∈ E, 2 ≤ X.card)
    (few : 5 * (L ∩ H).card + E.card < 4*d - 10*n) :
    ∃ S : Finset (Fin d), S.card = n+1 ∧ OhneT c (L ∩ H) S ∧ ∀ X ∈ E, ¬ X ⊆ S := by
  let D := univ.filter fun X => 2 ≤ X.card ∧ c X ∈ L ∩ H
  obtain ⟨K,kd,le,_,deckt⟩ := zwei8_minimal D (L ∩ H)
    (fun _ hx => (mem_filter.mp hx).2.2)
    (fun i hi s => g.beide i (mem_inter.mp hi).1 (mem_inter.mp hi).2 (s.mono fun _ _ => trivial))
  have kg : ∀ X ∈ K ∪ E, 2 ≤ X.card := fun X h =>
    (mem_union.mp h).elim (fun k => (mem_filter.mp (kd k)).2.1) (two X)
  obtain ⟨S,_,sz,frei⟩ := schluss_frei (K ∪ E) kg n univ (by
    rw [card_univ,Fintype.card_fin]; have := card_union_le K E; omega)
  refine ⟨S,sz,?_,fun X h => frei X (mem_union_right _ h)⟩
  intro X xs x2 t
  obtain ⟨Y,hy,yx⟩ := deckt X (mem_filter.mpr ⟨mem_univ _,x2,t⟩)
  exact frei Y (mem_union_left _ hy) (yx.trans xs)

def StufenRegel (c : Finset (Fin d) → Fin k) (L H : Finset (Fin k)) :=
  ∀ (S : Finset (Fin d)) (D : Finset (Fin k)), D ⊆ L \ H → S.card = 2 * D.card + 2 → 0 < D.card →
    (∀ i ∈ D, ¬ PreisLebt c i S) → c S ∈ L

theorem KleinsterPreisfehler.regel (m : KleinsterPreisfehler c P L H) :
    StufenRegel c L H := by
  intro S D sub sz pos no
  by_contra neu
  have ds : D ⊆ preisFehlt c L H S := by
    intro i hi
    refine mem_sdiff.mpr ⟨sub hi,?_⟩
    intro h
    obtain ⟨Y,hy,eq⟩ := mem_image.mp h
    exact no i hi ⟨Y,(mem_filter.mp hy).2,eq⟩
  have q : c S ∈ preisFrueh c L S :=
    mem_sdiff.mpr ⟨mem_image.mpr ⟨S,mem_powerset_self _,rfl⟩,neu⟩
  have := card_le_card ds
  have := card_pos.mpr (show (preisFrueh c L S).Nonempty from ⟨_,q⟩)
  have := preis_verlust m (card_pos.mp (by omega : 0 < S.card)).ne_empty
  omega

theorem ObererPreis.regel (a : ObererPreis c P L H) : StufenRegel c H L := by
  intro S D sub sz pos no
  by_contra neu
  have q : c S ∈ preisFrueh c H S :=
    mem_sdiff.mpr ⟨mem_image.mpr ⟨S,mem_powerset_self _,rfl⟩,neu⟩
  have r := a.verlust (by omega : 0 < S.card) (singleton_subset_iff.mpr q)
    (sub.trans (sdiff_subset_sdiff subset_union_left (Subset.refl _))) no
  rw [card_singleton] at r
  omega

theorem Auf.sperre (g : Geschlossen c P L H) (hi : i ∈ L)
    {Q : Finset (Fin d) → Prop} (s : Sechs c i fun X => X ⊂ S ∧ Q X) :
    ¬ PreisLebt c i S := by
  rintro ⟨Y,sy,e⟩
  apply g.unten Y trivial (e.symm ▸ hi)
  rw [e]
  exact s.mono fun _ h => ⟨trivial,h.1.trans_subset sy⟩

theorem Auf.vier_regel (g : Geschlossen c P L H) (r : StufenRegel c L H)
    (hi : i ∈ L \ H) (s4 : S.card = 4) (frei : c S ∉ L ∩ H)
    (alle : ∀ X ⊆ S, X.card = 2 → c X = i) : c S ∈ L \ H ∧ c S ≠ i := by
  have no : ¬ PreisLebt c i S := by
    refine g.sperre (mem_sdiff.mp hi).1 (Q := fun _ => True) ?_
    refine sechs_ebene (r := 2) (F := powersetCard 2 S)
      (by rw [card_powersetCard,s4]; decide) ?_ (fun _ h => (mem_powersetCard.mp h).2)
    intro X hx
    obtain ⟨xs,x2⟩ := mem_powersetCard.mp hx
    exact ⟨alle X xs x2,echt xs (by omega),trivial⟩
  have l := r S {i} (singleton_subset_iff.mpr hi) (by rw [s4,card_singleton])
    (by simp) (by simpa using no)
  exact ⟨mem_sdiff.mpr ⟨l,fun h => frei (mem_inter.mpr ⟨l,h⟩)⟩,
    fun e => no ⟨S,Subset.refl _,e⟩⟩

theorem Auf.mind_zwei (g : Geschlossen c P L H) (r : StufenRegel c L H)
    (s4 : S.card = 4) (clean : OhneT c (L ∩ H) S)
    (alt : ∀ X ⊆ S, X.card = 2 → c X ∈ L) : 2 ≤ (L \ H).card := by
  have farbe (X) (xs : X ⊆ S) (x2 : X.card = 2) : c X ∈ L \ H :=
    mem_sdiff.mpr ⟨alt X xs x2,fun h => clean X xs x2.ge (mem_inter.mpr ⟨alt X xs x2,h⟩)⟩
  obtain ⟨X,xs,x2⟩ := exists_subset_card_eq (by omega : 2 ≤ S.card)
  have hi := farbe X xs x2
  by_contra! h
  have all (j) (hj : j ∈ L \ H) : j = c X := by
    by_contra ne
    have q := card_le_card (insert_subset hj (singleton_subset_iff.mpr hi))
    rw [card_pair ne] at q
    omega
  obtain ⟨l,no⟩ := g.vier_regel r hi s4 (clean S (Subset.refl _) (by omega))
    (fun z hz z2 => all _ (farbe z hz z2))
  exact no (all _ l)

theorem Auf.mind_drei (g : Geschlossen c P L H) (r : StufenRegel c L H)
    (s9 : S.card = 9) (clean : OhneT c (L ∩ H) S)
    (alt : ∀ X ⊆ S, X.card = 2 → c X ∈ L) : 3 ≤ (L \ H).card := by
  obtain ⟨V,vs,v4⟩ := exists_subset_card_eq (by omega : 4 ≤ S.card)
  have le := g.mind_zwei r v4 (fun x xv => clean x (xv.trans vs))
    (fun x xv => alt x (xv.trans vs))
  by_contra! h
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp (show (L \ H).card = 2 by omega)
  have hu : u ∈ L \ H := by simp [eq]
  have hv : v ∈ L \ H := by simp [eq]
  have wahl (t) (ht : t ∈ L \ H) : t = u ∨ t = v := by
    simpa only [eq,mem_insert,mem_singleton] using ht
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (s := S) (by omega) x
  obtain ⟨Y,ys,y6,ru,rv⟩ := schluss_sechser c (a := u) (b := v) s9 hx hy yx.symm
    (fun X xs x2 _ => wahl _ (mem_sdiff.mpr ⟨alt X xs x2,fun l =>
      clean X xs x2.ge (mem_inter.mpr ⟨alt X xs x2,l⟩)⟩))
    (fun X xs x4 _ all => by
      obtain ⟨a,b⟩ := g.vier_regel r hu x4 (clean _ xs (by omega)) all
      exact (wahl _ a).resolve_left b)
    (fun X xs x4 _ all => by
      obtain ⟨a,b⟩ := g.vier_regel r hv x4 (clean _ xs (by omega)) all
      exact (wahl _ a).resolve_right b)
  have no (i) (hi : i ∈ L \ H) : ¬ PreisLebt c i Y := by
    rcases wahl i hi with rfl|rfl
    · exact g.sperre (mem_sdiff.mp hu).1 ru
    · exact g.sperre (mem_sdiff.mp hv).1 rv
  have l := r Y (L \ H) (Subset.refl _) (by omega) (by omega) no
  exact no _ (mem_sdiff.mpr ⟨l,fun h => clean _ ys (by omega) (mem_inter.mpr ⟨l,h⟩)⟩)
    (PreisLebt.selbst _ _)

end Kern
