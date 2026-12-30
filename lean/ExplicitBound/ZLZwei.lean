/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMarken

open Finset
open scoped BigOperators
namespace ZL
variable {B d k : ℕ} {c : Finset (Fin d) → Fin k} {P L K : Finset (Fin k)}
  {W T S : Finset (Fin d)} {u : Fin k → Fin d}

def Lokal (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) : Prop :=
  ∀ (K : Finset (Fin k)) (u : Fin k → Fin d) (T : Finset (Fin d)),
    Sterne c K u T → K.card = 2 → T.card = 6 → (∀ e ∈ T.powersetCard 2, c e ∈ K) →
    ∃ A G : Finset (Finset (Fin d)), Wahl c (K.image u) T 3 A ∧ Wahl c (K.image u) T 4 G ∧
      (∀ X ∈ A, c X ∈ L \ K) ∧ (∀ X ∈ G, c X ∈ L \ K) ∧ 15 ≤ (A.card-5)+(G.card-5)

theorem Minimal.finde (m : Minimal B c P L) (lok : Lokal c L) (s : Sterne c K u W)
    (k2 : K.card = 2) (ht : T ∈ W.powersetCard 6) :
    ∃ A G : Finset (Finset (Fin d)), Nutzbar c L (K.image u) T 3 A ∧
      Nutzbar c L (K.image u) T 4 G ∧
      15 ≤ ueber A + ueber G + 15 * voll c L (K.image u) T +
        15 * ((auf (fremd c K W) T).card : ℚ) := by
  obtain ⟨tw, t6⟩ := mem_powersetCard.mp ht
  have leer (i) : Nutzbar c L (K.image u) T i ∅ :=
    ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩
  have pos : 0 ≤ voll c L (K.image u) T := by unfold voll; split <;> norm_num
  by_cases ne : (auf (fremd c K W) T).Nonempty
  · have one : (1:ℚ) ≤ (auf (fremd c K W) T).card := by exact_mod_cast card_pos.mpr ne
    refine ⟨∅,∅,leer _,leer _,?_⟩
    simp only [ueber,card_empty,Nat.zero_sub,Nat.cast_zero]
    linarith
  have col (e) (he : e ∈ T.powersetCard 2) : c e ∈ K := by
    obtain ⟨et, ee⟩ := mem_powersetCard.mp he
    by_contra h
    exact ne ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨et.trans tw,ee⟩,h⟩,et⟩⟩
  have size : (K.image u ∪ T).card = 8 := by
    rw [card_union_of_disjoint (s.dis.mono_right tw), card_image_iff.mpr s.inj, k2, t6]
  have sub := m.sterneTot s tw t6.ge
  by_cases eq : K = tot c L (K.image u ∪ T)
  · have st : Sterne c K u T := ⟨s.inj,fun b hb hx => s.aussen b hb (tw hx),
      fun b hb x hx => s.farbe _ hb _ (tw hx)⟩
    obtain ⟨A,G,wa,wg,la,lg,num⟩ := lok K u T st k2 t6 col
    rw [eq] at la lg k2
    refine ⟨A,G,⟨wa,la,fun _ => k2.ge⟩,⟨wg,lg,fun _ => k2.ge⟩,?_⟩
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) pos)
    unfold ueber
    exact_mod_cast num
  · have := m.verlust (S := K.image u ∪ T) (card_pos.mp (by omega))
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    have v : voll c L (K.image u) T = 1 := ite_eq_left (by omega)
    refine ⟨∅,∅,leer _,leer _,?_⟩
    rw [v]
    simp [ueber]

theorem Minimal.zweiter (m : Minimal B c P L) (lok : Lokal c L) :
    Anteil 600 c L 2 3800000 (113/10000) := by
  intro K u W k2 wn s arm
  have a : Rahmen B c P L (K.image u) W Tafel.zwei :=
    ⟨m, arm, s.dis, (card_image_iff.mpr s.inj).trans k2, wn, by decide, Tafel.zweiOk.1⟩
  have sat := a.satt (by decide : 4 ≤ 6) (by decide)
  have ss : (𝔼 T ∈ W.powersetCard 6, voll c L (K.image u) T) ≤ (355000:ℚ) / 1000000 :=
    sat.trans (div_le_div_of_nonneg_right (by exact_mod_cast Tafel.zweiOk.2.1) (by norm_num))
  choose! F G h using fun T ht => m.finde lok s k2 (T := T) ht
  have drei := a.marken 3 (Or.inl rfl) Tafel.zweiOk.2.2.1 (fun T ht => (h T ht).1)
  have vier := a.marken 4 (Or.inr rfl) Tafel.zweiOk.2.2.2 (fun T ht => (h T ht).2.1)
  have rw' : 6 ≤ W.card := by omega
  have cost := le_expect (powersetCard_nonempty.mpr rw') (fun T ht => (h T ht).2.2)
  rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, fremdmittel _ _ (by decide) rw', wn, show Nat.choose 6 2 = 15 by decide] at cost
  unfold skala at drei vier
  push_cast at cost drei vier
  linarith only [cost, drei, vier, ss]

end ZL
