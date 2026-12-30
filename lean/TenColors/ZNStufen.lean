/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNNeun

open Finset
namespace Kern.ZN
variable {k d p l h s n : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

theorem schutz (st : System c P L H) {D : Finset (Fin k)} {S : Finset (Fin d)}
    (sub : D ⊆ L \ H) (off : Offen S) (size : d = S.card + n)
    (no : ∀ i ∈ D, ¬ PreisLebt c i S)
    (step : Stufe (P.card-D.card) n (L.card-D.card) H.card (L ∩ H).card) : c S ∈ L := by
  by_contra neu
  have dl : D ⊆ L := sub.trans sdiff_subset
  have dp := dl.trans st.teilL
  have nd (t) (ht : t ∈ H) : t ∉ D := fun h => (mem_sdiff.mp (sub h)).2 ht
  have eq : L \ D ∩ H = L ∩ H := by
    ext x
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,nd _ a.2⟩,a.2⟩⟩
  have ex : c S ∉ D := fun h => neu (dl h)
  refine st.eins8_abzug (n := n) (p := P.card-D.card) (L' := insert (c S) (L \ D)) (H' := H)
    (subset_univ S) (by rwa [card_univ,Fintype.card_fin]) dp
    (by have := card_le_card dp; omega)
    (fun x sx _ h => no _ h ⟨x,sx.subset,rfl⟩) ?_ nd ?_ (fun _ q => .inl q) ?_
  · intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact ex
    · exact (mem_sdiff.mp m).2
  · intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact .inr ⟨S,off,rfl,Subset.refl _⟩
    · exact .inl (mem_sdiff.mp m).1
  obtain ⟨a,b⟩ := neuer_anker (sdiff_subset_sdiff st.teilL (Subset.refl D))
    (show H ⊆ P \ D from fun t ht => mem_sdiff.mpr ⟨st.teilH ht,nd t ht⟩)
    (mem_sdiff.mpr ⟨st.farben S off,ex⟩) (fun m => neu (mem_sdiff.mp m).1)
  rw [eq,card_sdiff_of_subset dl,card_sdiff_of_subset dp] at b
  rw [a,card_sdiff_of_subset dl]
  rcases b with ⟨b,lt⟩ | ⟨b,lt⟩
  · rw [b]; exact step.1 lt
  · rw [b]; exact step.2 lt

theorem regel (st : System c P L H) (big : 6 < d)
    (atmost : (L \ H).card ≤ 2)
    (steps : ∀ i, 1 ≤ i → i ≤ (L \ H).card →
      Stufe (P.card-i) (d-(2*i+2)) (L.card-i) H.card (L ∩ H).card) :
    StufenRegel c L H := by
  intro S D sub sz pos no
  have le := card_le_card sub
  exact schutz st sub (offen_iff.mpr (by omega)) (by omega) no (steps _ pos le)

theorem Diff (L H : Finset (Fin k)) : (L \ H).card = L.card - (L ∩ H).card := by
  rw [← card_sdiff_of_subset (show L ∩ H ⊆ L from inter_subset_left)]
  congr 1
  ext
  simp

theorem D1 (dim : 4 < d) (hi : 0 < h) (few : 5*s < 4*(d+2)-30)
    (pair : Stufe p d (s+1) h s) (four : Stufe (p-1) (d-2) s h s) :
    Aus p (d+2) (s+1) h s := by
  intro k c P L H st cp cl ch cs
  obtain ⟨f,g,a⟩ := schliesse st (by omega) (by omega) (by omega)
  obtain ⟨X,x4,clean,_⟩ := g.marken (n := 3) ∅ (by simp) (by rw [cs,card_empty]; omega)
  have ex : (L \ H).card = 1 := by rw [Diff,cl,cs]; omega
  have r : StufenRegel f L H := by
    apply regel a (by omega) (by omega)
    intro i pos le
    rw [cp,cl,ch,cs,show i = 1 by omega,show d+2-(2*1+2) = d-2 by omega]
    exact four
  have le := g.mind_zwei r x4 clean (fun Y _ y2 =>
    a.schutz (by rw [cp,cl,ch,cs]; exact pair) Y (offen_iff.mpr (by omega)) y2.le)
  omega

theorem sauber (g : Geschlossen c P L H) (a : ℕ)
    (few : 2 * (5 * (L ∩ H).card) + a*(a+1)*n < 2*a*d) :
    ∃ S : Finset (Fin d), S.card = n+1 ∧ OhneT c (L ∩ H) S := by
  let D := univ.filter fun X => 2 ≤ X.card ∧ c X ∈ L ∩ H
  obtain ⟨K,kd,le,_,deckt⟩ := zwei8_minimal D (L ∩ H)
    (fun _ hx => (mem_filter.mp hx).2.2)
    (fun i hi s => g.beide i (mem_inter.mp hi).1 (mem_inter.mp hi).2 (s.mono fun _ _ => trivial))
  have pick : ∀ X : Finset (Fin d), ∃ e : Finset (Fin d), X ∈ K → e ⊆ X ∧ e.card = 2 := by
    intro X
    by_cases h : X ∈ K
    · obtain ⟨e,q⟩ := exists_subset_card_eq (mem_filter.mp (kd h)).2.1
      exact ⟨e,fun _ => q⟩
    · exact ⟨∅,fun z => (h z).elim⟩
  choose e he using pick
  have graph : Eins8Graph univ (K.image e) := by
    intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨(he Y hy).2,subset_univ _⟩
  obtain ⟨V,_,frei,b⟩ := eins8_unabh a _ rfl graph
  rw [card_univ,Fintype.card_fin] at b
  have sz : n < V.card := by
    by_contra! h
    have := Nat.mul_le_mul_left (a*(a+1)) h
    have := (card_image_le (s := K) (f := e)).trans le
    omega
  obtain ⟨S,sv,sn⟩ := exists_subset_card_eq sz
  refine ⟨S,sn,?_⟩
  intro X xs x2 t
  obtain ⟨Y,hy,yx⟩ := deckt X (mem_filter.mpr ⟨mem_univ _,x2,t⟩)
  exact frei (e Y) (mem_image_of_mem e hy) ((he Y hy).1.trans (yx.trans (xs.trans sv)))

theorem D2 (dim : 4 < d) (hi : 0 < h) (a : ℕ) (few : 2*(5*s) + a*(a+1)*8 < 2*a*(d+2))
    (pair : Stufe p d (s+2) h s) (four : Stufe (p-1) (d-2) (s+1) h s)
    (six : Stufe (p-2) (d-4) s h s) : Aus p (d+2) (s+2) h s := by
  intro k c P L H st cp cl ch cs
  obtain ⟨f,g,u⟩ := schliesse st (by omega) (by omega) (by omega)
  obtain ⟨X,x9,clean⟩ := sauber (n := 8) g a (by rw [cs]; exact few)
  have ex : (L \ H).card = 2 := by rw [Diff,cl,cs]; omega
  have r : StufenRegel f L H := by
    apply regel u (by omega) (by omega)
    intro i pos le
    rw [cp,cl,ch,cs]
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [show d+2-(2*1+2) = d-2 by omega]; exact four
    · rw [show d+2-(2*2+2) = d-4 by omega]; exact six
  have le := g.mind_drei r x9 clean (fun Y _ y2 =>
    u.schutz (by rw [cp,cl,ch,cs]; exact pair) Y (offen_iff.mpr (by omega)) y2.le)
  omega
end Kern.ZN
