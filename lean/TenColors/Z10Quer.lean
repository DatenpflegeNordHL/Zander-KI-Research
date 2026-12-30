/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Nummer

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H : Finset (Fin k)}
    {X U R V : Finset (Fin 32)} {a : Fin k} {x : Fin 32}

namespace Eng
variable (h : Eng c P L H R U a)
include h
theorem markiert {r : ℕ} {F : Finset (Finset (Fin 32))}
    (pos : 0 < r) (lt : r < 8) (sub : F ⊆ U.powersetCard r)
    (col : ∀ T ∈ F, c T ∈ L ∧ c T ≠ a) : F.card ≤ 10 := by
  have n : (L.erase a).card = 2 := by rw [card_erase_of_mem h.ma,h.cl]
  obtain ⟨b,j,_,eq⟩ := card_eq_two.mp n
  have ns (z) (m : z ∈ ({b,j} : Finset (Fin k))) : ¬ Sperre c U z := by
    rw [← eq,mem_erase] at m
    exact fun sp => h.frei z (mem_erase.mpr ⟨m.1,mem_insert_of_mem m.2⟩) (weg_alt h.st m.2 sp)
  apply nur_zwei (ns b (by simp)) (ns j (by simp)) pos (by rw [h.u];exact lt) sub
  intro T t
  have m := mem_erase.mpr (col T t).symm
  rwa [eq,mem_insert,mem_singleton] at m

theorem quer (g : Gleich c X a) (big : 11 ≤ X.card) (vx : U \ R ⊆ X)
    (xr : x ∈ R) (xx : x ∈ X) : False := by
  obtain ⟨φ,l,z⟩ := nummer h.sechs (show x ∉ U \ R from fun m => (mem_sdiff.mp m).2 xr)
  have su : univ.map φ ⊆ U := by rw [z];exact insert_subset (h.ru xr) sdiff_subset
  have sx : univ.map φ ⊆ X := by rw [z];exact insert_subset xx vx
  obtain ⟨G,sub,many,w⟩ := h.sieben l
  let f (T : Tafel.Teil) := c (T.map φ) = a
  let E := ((univ : Tafel.Teil).powersetCard 3).filter (fun T => ¬ f T)
  have few : E.card ≤ 10 := by
    rw [← card_map (mapEmbedding φ).toEmbedding]
    apply h.markiert (by decide : 0 < 3) (by decide)
    · apply Subset.trans _ (powersetCard_mono su)
      rw [powersetCard_map]
      exact map_subset_map.mpr (filter_subset _ _)
    intro Y m
    obtain ⟨T,mt,rfl⟩ := mem_map.mp m
    obtain ⟨n,d⟩ := mem_filter.mp mt
    obtain ⟨q,r⟩ := mem_powersetCard.mp n
    exact ⟨h.toStart.dreier g big ((map_subset_map.mpr q).trans sx)
      (by change (T.map φ).card = 3;rw [card_map,r]),d⟩
  apply Tafel.schnitt sub many (show E ⊆ (univ : Tafel.Teil).powersetCard 3 from filter_subset _ _) few
  intro e m
  have em := sub m
  have v := (im.mp (h.klein l em).2).2.2
  let D := ((univ : Tafel.Teil) \ e).powersetCard 3
  have d : D.card = 10 := by
    obtain ⟨_,r⟩ := mem_powersetCard.mp em
    unfold D
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,r]
    decide
  have upper : (D.filter f).card ≤ 5 := by
    by_contra! h6
    apply w e m
    apply weg_alt h.st h.ma
    rw [← card_map (mapEmbedding φ).toEmbedding] at h6
    refine rang (r := 3) ?_ (by decide) (by omega) h6 ?_
    · have a1 : (univ \ e).map φ ⊆ U \ e.map φ := by
        rw [map_sdiff];exact sdiff_subset_sdiff su (Subset.refl _)
      apply Subset.trans _ (powersetCard_mono a1)
      rw [powersetCard_map]
      exact map_subset_map.mpr (filter_subset _ _)
    intro T t
    obtain ⟨Y,y,rfl⟩ := mem_map.mp t
    exact (mem_filter.mp y).2
  have q : D.filter (fun T => ¬ f T) ⊆ E.filter (fun T => Disjoint T e) := by
    intro T m
    obtain ⟨n,u⟩ := mem_filter.mp m
    obtain ⟨s,r⟩ := mem_powersetCard.mp n
    obtain ⟨t,dj⟩ := subset_sdiff.mp s
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨t,r⟩,u⟩,dj⟩
  have zf : (D.filter f).card + (D.filter (fun T => ¬ f T)).card = D.card :=
    card_filter_add_card_filter_not (s := D) f
  exact le_trans (by omega) (card_le_card q)
end Eng

theorem Start.beruehrung (h : Start c P L H) (g : Gleich c X a) (big : 11 ≤ X.card)
    (xr : x ∈ R) (xx : x ∈ X) (r : R.card = 2) : c R ∈ L := by
  by_contra neu
  have ma : a ∈ L := by rw [← g x xx];exact h.ein _
  have p : Paar c P L H R a 2 := ⟨h,r,by decide,neu,ma⟩
  obtain ⟨U,eng,v⟩ := p.eng_gleich g big
  exact eng.quer g big v xr xx
end Kern.ZN.Z10
