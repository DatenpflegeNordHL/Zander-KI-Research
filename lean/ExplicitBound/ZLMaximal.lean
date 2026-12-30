/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLSeiten

open Finset
namespace ZL.Zahl
variable {d k B m n r : ℕ} {c : Finset (Fin d) → Fin k} {a b : Fin k} {K : Finset (Fin k)}
  {X Y W U : Finset (Fin d)} {x : Fin d} {E : Finset (Finset (Fin d))}

theorem maximal (c : Finset (Fin d) → Fin k) (ne : W.Nonempty) (sub : E ⊆ W.powersetCard 2) :
    ∃ x ∈ W, ∃ a : Fin k, Deckel c E W (blatt c E x a W).card := by
  let f (z : Fin d × Fin k) := grad c E z.1 z.2
  obtain ⟨y,hy⟩ := ne
  have p : (W ×ˢ (univ : Finset (Fin k))).Nonempty :=
    ⟨(y,c ∅),mem_product.mpr ⟨hy,mem_univ _⟩⟩
  obtain ⟨⟨x,a⟩,hx,hh⟩ := exists_max_image _ f p
  have xm : x ∈ W := (mem_product.mp hx).1
  refine ⟨x,xm,a,?_⟩
  rw [← (innen_gegen sub).grad_eq xm]
  exact fun z hz b => hh (z,b) (mem_product.mpr ⟨hz,mem_univ _⟩)

theorem maximal_fremd (c : Finset (Fin d) → Fin k) (a : Fin k)
    (ne : W.Nonempty) (wu : W ⊆ U) :
    Deckel c (fremd c {a} W) W 0 ∨
    ∃ y ∈ W, ∃ b, ∃ T ⊆ W, a ≠ b ∧ Kontakt c U y b T ∧
      Deckel c (fremd c {a} W) W T.card := by
  obtain ⟨y,hy,b,cap⟩ := maximal c ne (fremd_sub c {a} W)
  by_cases eq : a = b
  · subst b
    left
    intro z hz i
    apply (cap z hz i).trans
    rw [← (innen_gegen (fremd_sub _ _ _)).grad_eq hy]
    exact nur_rot a y W c
  · have su := (fremd_mono c wu (Subset.refl ({a} : Finset (Fin k)))).trans (fremd_sub _ _ _)
    exact Or.inr ⟨y,hy,b,_,blatt_sub,eq,kontakt_blatt su (wu hy) b W,cap⟩

def Erfolg (c : Finset (Fin d) → Fin k) (a : Fin k) (W : Finset (Fin d)) (r : ℕ) : Prop :=
  ∃ x ∈ W, ∃ V ⊆ W, V.card = r ∧ Kontakt c W x a V

theorem keinErfolg (h : ¬ Erfolg c a W r) (x) (hx : x ∈ W) :
    1 + grad c (W.powersetCard 2) x a ≤ r := by
  rw [(innen_gegen (Subset.refl _)).grad_eq hx]
  by_contra fail
  obtain ⟨V,sub,sz⟩ := exists_subset_card_eq
    (show r ≤ (blatt c (W.powersetCard 2) x a W).card by omega)
  exact h ⟨x,hx,V,sub.trans blatt_sub,sz,(kontakt_blatt (Subset.refl _) hx a W).teil sub⟩

theorem Deckel_erfolg {ρ : ℚ} (ne : 0 < W.card)
    (ob : 2 * ((fremd c {a} W).card:ℚ) ≤ ρ * W.card^2 + W.card * (m:ℚ))
    (ok : (r:ℚ) + ρ * W.card + m < W.card) : Erfolg c a W r := by
  by_contra h
  have t := bilanz_rot (union_empty W) (disjoint_empty_right W) (keinErfolg h)
  rw [zwischen_leer,card_empty,add_zero] at t
  have lo : (W.card:ℚ) * W.card ≤ W.card * (r:ℚ) + 2 * (fremd c {a} W).card := by
    exact_mod_cast t
  have wp : 0 < (W.card:ℚ) := by positivity
  linarith only [lo,ob,mul_lt_mul_of_pos_left ok wp]

theorem Kontakt.erweitern (h : Kontakt c W x a X) (wu : W ⊆ U) : Kontakt c U x a X :=
  ⟨wu h.mitte,h.aussen,h.sub.trans wu,h.farbe⟩

end ZL.Zahl
