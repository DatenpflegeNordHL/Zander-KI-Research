/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLBogenSumme
import ExplicitBound.ZLGraphForm
import ExplicitBound.ZLM0Ende
import ExplicitBound.ZLM1Ende
import ExplicitBound.ZLM2Ende
import ExplicitBound.ZLM3Ende
import ExplicitBound.ZLM4Ende
import ExplicitBound.ZLM5Ende

open Finset
namespace ZL
namespace Acht.Mehr
variable {d k B0 : ℕ} {c : Finset (Fin d) → Fin k} {K L P : Finset (Fin k)}
  {T W : Finset (Fin d)} {u : Fin k → Fin d} {H : G}

theorem zuteilung (m : Minimal B0 c P L) (s : Sterne c K u T)
    (t : T.card = 6) (n : Bedarf H) (h : Bereit c K u T (innen.powersetCard 2 \ H)) :
    ∃ C, C ≤ 16 ∧ BogenRegel H C ∧ Breit c L K u T C := by
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := formenwert
  rcases n with n|rfl|rfl|rfl|rfl|rfl|rfl
  · have leer (i) : Wahl c (K.image u) T i ∅ := ⟨by simp, by simp, by simp⟩
    exact ⟨0,by decide,n,∅,∅,leer _,leer _,by simp,by simp,Nat.zero_le _⟩
  · exact ⟨16,by decide,v0,G0.beleg m s t h⟩
  · exact ⟨11,by decide,v1,G1.beleg m s t h⟩
  · exact ⟨4,by decide,v2,G2.beleg m s t (umlegen h)⟩
  · exact ⟨6,by decide,v3,G3.beleg m s t h⟩
  · exact ⟨2,by decide,v4,G4.beleg m s t h⟩
  · exact ⟨2,by decide,v5,G5.beleg m s t h⟩

theorem sechs (m : Minimal B0 c P L) (s : Sterne c K u T)
    (k2 : K.card = 2) (t : T.card = 6) (tw : T ⊆ W) :
    ∃ C, C ≤ 16 ∧ BogenRegel (auf (fremd c K W) T) C ∧ Breit c L K u T C := by
  obtain ⟨f,a,b,H,n,h,sub,hk⟩ := graphForm c u k2 t
  have r : Bereit c K u T (innen.powersetCard 2 \ H) := by
    refine ⟨f,a,b,n,?_⟩
    intro e he
    obtain ⟨hei,hne⟩ := mem_sdiff.mp he
    exact Classical.byContradiction fun ne => hne ((hk e hei).mpr ne)
  obtain ⟨C,c16,reg,br⟩ := zuteilung m s t h r
  have inj := (n.ganz s t).1
  rw [bild n inj tw sub hk]
  exact ⟨C,c16,nummerRegel inj reg,br⟩

end Acht.Mehr

variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {K L P : Finset (Fin k)}
  {T W : Finset (Fin d)} {u : Fin k → Fin d}

theorem BogenRegel.gilt {E : Finset (Finset (Fin d))} {C : ℕ} (h : BogenRegel E C) :
    128 + zusatz E ≤ 44 * (E.card : ℚ) + 8 * C := by
  have hh : (128:ℚ) + 3 * bogen E 3 ≤ 44 * E.card + 4 * bogen E 4 + 8 * C := by
    exact_mod_cast h
  unfold zusatz
  linarith

theorem Minimal.sechser (m : Minimal B c P L) (s : Sterne c K u W)
    (k2 : K.card = 2) (ht : T ∈ W.powersetCard 6) :
    ∃ A G : Finset (Finset (Fin d)), Nutzbar c L (K.image u) T 3 A ∧
      Nutzbar c L (K.image u) T 4 G ∧
      128 + zusatz (auf (fremd c K W) T) ≤
        44 * ((auf (fremd c K W) T).card : ℚ) + 8 * ueber A + 8 * ueber G +
        128 * voll c L (K.image u) T := by
  obtain ⟨tw,t6⟩ := mem_powersetCard.mp ht
  have st : Sterne c K u T := ⟨s.inj,fun b hb hx => s.aussen b hb (tw hx),
    fun b hb x hx => s.farbe _ hb _ (tw hx)⟩
  obtain ⟨C,c16,reg,A,G,wa,wg,la,lg,num⟩ := Acht.Mehr.sechs m st k2 t6 tw
  have h := reg.gilt
  have pos : 0 ≤ voll c L (K.image u) T := by unfold voll; split <;> norm_num
  by_cases eq : K = tot c L (K.image u ∪ T)
  · rw [eq] at la lg k2
    refine ⟨A,G,⟨wa,la,fun _ => k2.ge⟩,⟨wg,lg,fun _ => k2.ge⟩,?_⟩
    have le : (C:ℚ) ≤ ueber A + ueber G := by unfold ueber; exact_mod_cast num
    linarith only [h,le,pos]
  · have size : (K.image u ∪ T).card = 8 := by
      rw [card_union_of_disjoint (s.dis.mono_right tw), card_image_iff.mpr s.inj, k2, t6]
    have := m.verlust (S := K.image u ∪ T) (card_pos.mp (by omega))
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨m.sterneTot s tw t6.ge,eq⟩)
    have v : voll c L (K.image u) T = 1 := ite_eq_left (by omega)
    have leer (i) : Nutzbar c L (K.image u) T i ∅ :=
      ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩
    refine ⟨∅,∅,leer _,leer _,?_⟩
    rw [v]
    simp only [ueber,card_empty,Nat.zero_sub,Nat.cast_zero]
    linarith only [h, show (C:ℚ) ≤ 16 by exact_mod_cast c16]

end ZL
