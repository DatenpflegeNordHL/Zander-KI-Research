/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Quer

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H : Finset (Fin k)}
    {X U R V : Finset (Fin 32)} {a : Fin k}

namespace Eng
variable (h : Eng c P L H R U a)
include h
theorem getrennt :
    ∃ Y ⊆ U, ∃ Z ⊆ U, Y.card = 6 ∧ Z.card = 6 ∧ (Y ∩ Z).card = 4 ∧
      ¬ Weg c H Y a ∧ ¬ Weg c H Z a := by
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < R.card by rw [h.r]; decide)
  obtain ⟨φ,l,_⟩ := nummer h.sechs (show x ∉ U \ R from fun z => (mem_sdiff.mp z).2 m)
  obtain ⟨G,sub,many,w⟩ := h.sieben l
  obtain ⟨e,em,d,dm,ds⟩ := Tafel.getrennt sub many
  obtain ⟨s,m1⟩ := h.klein l (sub em)
  obtain ⟨t,m2⟩ := h.klein l (sub dm)
  refine ⟨_,sdiff_subset,_,sdiff_subset,(im.mp m1).2.2,(im.mp m2).2.2,?_,w _ em,w _ dm⟩
  have eq : (U \ e.map φ) ∩ (U \ d.map φ) = U \ (e.map φ ∪ d.map φ) := by
    ext i
    simp only [mem_sdiff,mem_inter,mem_union,not_or]
    tauto
  rw [eq,card_sdiff_of_subset (union_subset s t),
    card_union_of_disjoint ((disjoint_map φ).mpr ds),card_map,card_map,h.u,
    (mem_powersetCard.mp (sub em)).2,(mem_powersetCard.mp (sub dm)).2]

def andere (c : Finset (Fin 32) → Fin k) (a : Fin k) (V : Finset (Fin 32)) :=
  (V.powersetCard 2).filter fun T => c T ≠ a

theorem viele (n : V.card = 6) (w : ¬ Weg c H V a) : 10 ≤ (andere c a V).card := by
  have z := wenig (fun s => w (weg_alt h.st h.ma s))
    (by decide : 0 < 2) (by omega) (Subset.refl (V.powersetCard 2))
  have b : (farbe c (V.powersetCard 2) a).card + (andere c a V).card = (V.powersetCard 2).card :=
    card_filter_add_card_filter_not (s := V.powersetCard 2) (fun T => c T = a)
  rw [card_powersetCard,n,show Nat.choose 6 2 = 15 by decide] at b
  omega

theorem vierzehn : 14 ≤ (andere c a U).card := by
  obtain ⟨Y,y,Z,z,n,m,r,b,d⟩ := h.getrennt
  have low := h.viele n b
  have low' := h.viele m d
  have sub (T) (s : T ⊆ U) : andere c a T ⊆ andere c a U := by
    intro W u
    obtain ⟨q,v⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨powersetCard_mono s q,v⟩
  have small : andere c a Y ∩ andere c a Z ⊆ (Y ∩ Z).powersetCard 2 := by
    intro T t
    obtain ⟨e,f⟩ := mem_inter.mp t
    obtain ⟨p,q⟩ := mem_powersetCard.mp (mem_filter.mp e).1
    exact mem_powersetCard.mpr ⟨subset_inter p (mem_powersetCard.mp (mem_filter.mp f).1).1,q⟩
  have i := card_le_card small
  rw [card_powersetCard,r,show Nat.choose 4 2 = 6 by decide] at i
  have u := card_le_card (union_subset (sub _ y) (sub _ z))
  have j := card_union_add_card_inter (andere c a Y) (andere c a Z)
  omega

theorem aussen (g : Gleich c X a) (big : 11 ≤ X.card) (vx : U \ R ⊆ X) : False := by
  have few : ((andere c a U).erase R).card ≤ 10 := by
    apply h.markiert (by decide : 0 < 2) (by decide) ((erase_subset _ _).trans (filter_subset _ _))
    intro T t
    obtain ⟨ne,m⟩ := mem_erase.mp t
    obtain ⟨u,l⟩ := mem_filter.mp m
    obtain ⟨s,r⟩ := mem_powersetCard.mp u
    have ns : ¬ T ⊆ R := fun sub => ne (eq_of_subset_of_card_le sub (by rw [r,h.r]))
    obtain ⟨x,xt,nx⟩ := not_subset.mp ns
    exact ⟨h.toStart.beruehrung g big xt (vx (mem_sdiff.mpr ⟨s xt,nx⟩)) r,l⟩
  have := h.vierzehn
  have m : R ∈ andere c a U := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨h.ru,h.r⟩,fun e => h.neu (e.symm ▸ h.ma)⟩
  rw [card_erase_of_mem m] at few
  omega
end Eng

theorem Start.paare (h : Start c P L H) (r : R.card = 2) : c R ∈ L := by
  by_contra neu
  obtain ⟨a,ma,X,_,big,g⟩ := klasse_gross
    (show ∀ x ∈ (univ : Finset (Fin 32)), c {x} ∈ L from fun x _ => h.ein x)
    (show L.card * 10 < (univ : Finset (Fin 32)).card by rw [h.cl,card_univ,Fintype.card_fin];decide)
  have p : Paar c P L H R a 2 := ⟨h,r,by decide,neu,ma⟩
  obtain ⟨U,eng,v⟩ := p.eng_gleich g big
  exact eng.aussen g big v

end Kern.ZN.Z10
