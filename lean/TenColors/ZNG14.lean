/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14Clean

open Finset
namespace Kern.ZN.G14
theorem result : Innen 9 14 7 6 := by
  intro k c P L H st cp cl ch cs old high
  have hs : (H ∩ L).card = 6 := by rw [inter_comm,cs]
  have low := few st cs
  have top := few st.spiegel hs
  have aa := limit st cs 5 (by decide) (by decide)
  have bb := limit st cs 9 (by decide) (by decide)
  have cc := limit st cs 7 (by decide) (by decide)
  let R := (poor (dual c) H L).image (·ᶜ)
  have rb : R.card ≤ 913 := card_image_le.trans top
  obtain ⟨p,lo,hi,mid⟩ := clean (poor c L H ∪ marks c L H 5) (R ∪ marks c L H 9)
    (marks c L H 7) ((card_union_le _ _).trans (by omega)) ((card_union_le _ _).trans (by omega)) cc
  have l : cut p 5 ∉ poor c L H := fun m => lo (mem_union_left _ m)
  have r : (cut p 9)ᶜ ∉ poor (dual c) H L := fun m =>
    hi (mem_union_left _ (show cut p 9 ∈ R from mem_image.mpr ⟨_,m,compl_compl _⟩))
  have x5 := cut_size p 5 (by decide)
  have y9 := cut_size p 9 (by decide)
  have r5 : (cut p 9)ᶜ.card = 5 := by rw [card_compl,Fintype.card_fin,y9]
  have xy := cut_mono p (by decide : 5 ≤ 9)
  have one : (P \ (L ∪ H)).card = 1 := by
    rw [card_sdiff_of_subset (union_subset st.teilL st.teilH)]
    have := card_union_add_card_inter L H
    omega
  obtain ⟨f,hf⟩ := card_eq_one.mp one
  have color (W : X) (xw : cut p 5 ⊆ W) (wy : W ⊆ cut p 9) (nm : W ∉ marks c L H W.card) :
      c W = f := by
    have := card_le_card xw
    have := card_le_card wy
    have ow : Offen W := offen_iff.mpr (by omega)
    have m : c W ∉ L ∩ H := fun m => nm (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,m⟩)
    have a := block st cl cs old x5 l xw ow m
    have b := block st.spiegel ch hs high r5 r (compl_subset_compl.mpr wy) ow.compl
    rw [dual,compl_compl,inter_comm] at b
    apply mem_singleton.mp
    rw [← hf]
    exact mem_sdiff.mpr ⟨st.farben _ ow,fun g => (mem_union.mp g).elim a (b m)⟩
  have x := color _ (Subset.refl _) xy (by rw [x5];exact fun m => lo (mem_union_right _ m))
  have y := color _ xy (Subset.refl _) (by rw [y9];exact fun m => hi (mem_union_right _ m))
  apply st.frei _ _ (offen_iff.mpr (by omega)) (offen_iff.mpr (by omega)) (x.trans y.symm)
  have six : 6 ≤ (band (cut p 5) (cut p 9) 7).card := by
    rw [card_band xy (by omega),x5,y9]; decide
  refine sechs_ebene six ?_ (fun _ m => (mem_band.mp m).2.2)
  intro W m
  obtain ⟨u,v,w⟩ := mem_band.mp m
  exact ⟨(color W u v (by rw [w];exact mid W m)).trans x.symm,offen_iff.mpr (by omega),
    Finset.ssubset_iff_subset_ne.mpr ⟨u,fun h => by rw [h] at x5;omega⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨v,fun h => by rw [h] at w;omega⟩⟩
end Kern.ZN.G14

theorem Kern.ZN.neun_eins
    (g26 : Kern.Stufe 8 22 3 4 1 → Kern.Stufe 7 20 2 4 1 → Kern.ZN.Innen 9 26 4 1) :
    ∀ s, Kern.Aus 9 30 3 3 s := Kern.ZN.neun_zwei Kern.ZN.G14.result g26
